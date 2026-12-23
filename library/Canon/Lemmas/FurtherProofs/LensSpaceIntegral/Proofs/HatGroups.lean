/-
Lemmas only: a bound on the signed hat groups modulo a prime passes to every diagram of a manifold.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SystemGauge
import Canon.Lemmas.FloerApplications.LensSpace.Integral.StaircaseClasses
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.LensGroups

/-!
# The dimension of the signed hat groups modulo a prime

Moves keep the signed hat groups over the integers, and these determine the dimension of the
homology modulo a prime.  So a bound on this dimension for one system of one diagram with one
basepoint of a rational homology sphere holds for all systems of all such diagrams.

## Main definitions

* `FurtherProofs.LensSpaceIntegral.HasHatBound`: the bound.

## Main results

* `FurtherProofs.LensSpaceIntegral.hasHatBound_of_rank`: the bound from one system.
* `FurtherProofs.LensSpaceIntegral.HasHatBound.natCard_le`: what it says of the complexes.
* `FurtherProofs.LensSpaceIntegral.HasHatBound.of_isDiagramOf`: all diagrams.
-/

open Set Relation Module Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.LensSpace
open FarFloer.Signs (HasSameLineGroups HasSignedEnds IsBlockedClass blockedDifferential
  blockedDifferential_single_apply hasBlockedSquareZero hasSameLineGroups_self lineGroup
  signedCount_eq_zero_of_level_ne)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

section Algebra

/-- The elements modulo `l` and those killed by `l` together. -/
def modCount (l : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  Nat.card (G ⧸ (nsmulAddMonoidHom l : G →+ G).range) *
    Nat.card (nsmulAddMonoidHom l : G →+ G).ker

/-- Isomorphic groups have one count. -/
theorem modCount_congr (l : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    modCount l G = modCount l H := by
  rw [modCount, modCount]
  congr 1
  · refine Nat.card_congr (QuotientAddGroup.congr _ _ e ?_).toEquiv
    ext a
    constructor
    · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
      exact ⟨e c, (map_nsmul e l c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨l • e.symm c, ⟨e.symm c, rfl⟩, by simp⟩
  · refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => ?_)
    show l • a = 0 ↔ l • e a = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]

section Part

variable {k X : Type*} [CommRing k] {D : (X →₀ k) →ₗ[k] (X →₀ k)} {S : Set X}
  {d : (S →₀ k) →ₗ[k] (S →₀ k)} (h : ∀ x y : S, d (single x 1) y = D (single x.1 1) y)
  (hS : ∀ x y, D (single x 1) y ≠ 0 → (y ∈ S ↔ x ∈ S))
include h hS

/-- The span of a part kept by an endomorphism includes with its entries. -/
theorem apply_lmapDomain_val (v : S →₀ k) :
    D (lmapDomain k k Subtype.val v) = lmapDomain k k Subtype.val (d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single x a =>
    rw [← smul_single_one x a]
    simp only [map_smul]
    refine congrArg (a • ·) (Finsupp.ext fun y => ?_)
    rw [lmapDomain_apply, mapDomain_single, lmapDomain_apply]
    by_cases hy : y ∈ S
    · exact (h x ⟨y, hy⟩).symm.trans (mapDomain_apply Subtype.val_injective _ ⟨y, hy⟩).symm
    · exact (not_not.1 fun hne => hy ((hS x y hne).2 x.2)).trans
        (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)).symm

/-- A part of a differential is a differential. -/
theorem part_apply_self (hD : ∀ v, D (D v) = 0) (v : S →₀ k) : d (d v) = 0 :=
  mapDomain_injective Subtype.val_injective (by
    rw [mapDomain_zero]
    change lmapDomain k k Subtype.val (d (d v)) = 0
    rw [← apply_lmapDomain_val h hS, ← apply_lmapDomain_val h hS, hD])

end Part

/-- A part kept by a differential has at most the homology of the whole. -/
theorem natCard_part_le {k X : Type*} [Field k] {D : (X →₀ k) →ₗ[k] (X →₀ k)} {S : Set X}
    {d : (S →₀ k) →ₗ[k] (S →₀ k)} (h : ∀ x y : S, d (single x 1) y = D (single x.1 1) y)
    (hS : ∀ x y, D (single x 1) y ≠ 0 → (y ∈ S ↔ x ∈ S)) [Finite X] (hD : D ∘ₗ D = 0) {n : ℕ}
    (hn : Nat.card X ≤ n + 2 * finrank k (LinearMap.range D)) :
    Nat.card S ≤ n + 2 * finrank k (LinearMap.range d) := by
  classical
  have hval : Function.Injective (lmapDomain k k (Subtype.val : S → X)) :=
    mapDomain_injective Subtype.val_injective
  have hu : blockMap d univ = d := by
    refine LinearMap.ext fun v => ?_
    have hc : ∀ w : S →₀ k, coordProj k univ w = w := fun w => Finsupp.ext fun i => by
      simp [coordProj_apply]
    simp only [blockMap, LinearMap.comp_apply, hc]
  have hc : ∀ v : S →₀ k, coordProj k S (lmapDomain k k Subtype.val v) =
      lmapDomain k k Subtype.val v := fun v => Finsupp.ext fun y => by
    rw [coordProj_apply]
    split_ifs with hy
    · rfl
    · exact (mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hy (hq ▸ q.2)).symm
  have h₀ : blockRank D S = finrank k (LinearMap.range d) := by
    rw [← hu]
    refine blockRank_eq_of_intertwine (lmapDomain k k Subtype.val) ?_ ?_ fun v _ => ?_
    · rw [lmapDomain_supported, image_univ, Subtype.range_coe]
    · rw [LinearMap.ker_eq_bot.2 hval]
      exact disjoint_bot_right
    · rw [hu, blockMap, LinearMap.comp_apply, LinearMap.comp_apply, hc,
        apply_lmapDomain_val h hS, hc]
  have h₁ := finrank_range_le_sum_blockRank (lab := fun x => (x ∈ S : Prop))
    fun x y hxy => propext (hS x y hxy)
  have h₂ := two_mul_blockRank_le (D := D) (P := Sᶜ) (blockMap_comp_self hD
      fun p hp r _ y h1 _ => fun hy => hp ((hS p y h1).1 hy))
  have e₁ : (fun x => (x ∈ S : Prop)) ⁻¹' {True} = S := by ext; simp
  have e₂ : (fun x => (x ∈ S : Prop)) ⁻¹' {False} = Sᶜ := by ext; simp
  rw [Fintype.univ_Prop, Finset.sum_pair (by simp), e₁, e₂] at h₁
  have h₃ := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h₃
  omega

end Algebra

/-- At generic paths the groups of the levels of every system have at most `n` dimensions modulo
`l`. -/
def HasHatBound (l : ℕ) (P : MarkedDiagram) (n : ℕ) : Prop :=
  ∀ A : AnalyticData P.1, A.HoldsForGenericPath fun J =>
    ∀ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ), P.1.IsLevel P.2 L →
      ∀ b, modCount l (lineGroup P.1 P.2 o J L b) ≤ l ^ n

/-- The bound passes to a diagram whose systems have counterparts. -/
theorem HasHatBound.of_hasSameLineGroups {l n : ℕ} {P Q : MarkedDiagram} (hP : HasHatBound l P n)
    (h : HasSameLineGroups P Q) : HasHatBound l Q n := fun A' => by
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.1
  obtain ⟨Good, Good', hG, ⟨t, ht, hd, hGood'⟩, hiso⟩ := h A A'
  obtain ⟨J, hJ, hbound⟩ :=
    Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hG (hP A)
  refine ⟨t, ht, hd, fun J' hJ' o' L' hL' b => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ := hiso J J'.1 hJ (hGood' J' hJ') o' L' hL'
  exact (modCount_congr l (hgroup b).some).symm.trans_le (hbound o L hL _)

variable {D : PointedDiagram} {l n : ℕ} [Fact l.Prime]

/-- Two systems on a rigid diagram with one basepoint have one rank modulo a number. -/
theorem finrank_range_eq_of_systems (hk : D.k = 1) (hR : IsRigid D ∅) {A : AnalyticData D}
    (o o' : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    finrank (ZMod l) (LinearMap.range (reduceMod (blockedDifferential ∅ o J) l)) =
      finrank (ZMod l) (LinearMap.range (reduceMod (blockedDifferential ∅ o' J) l)) := by
  obtain ⟨s, hs⟩ := exists_signs_signedCount_eq_of_one hk hR o o'
  obtain ⟨E, hE⟩ := exists_equiv_of_signs (δ := reduceMod (blockedDifferential ∅ o J) l)
    (H := reduceMod (blockedDifferential ∅ o J) l) (H' := reduceMod (blockedDifferential ∅ o' J) l)
    s (fun x y => by
      rw [reduceMod_single_apply, reduceMod_single_apply, blockedDifferential_single_apply,
        blockedDifferential_single_apply, hs]
      push_cast
      rfl) (LinearEquiv.refl _ _) fun _ => rfl
  rw [← LinearEquiv.finrank_map_eq E, ← LinearMap.range_comp,
    show E.toLinearMap ∘ₗ reduceMod (blockedDifferential ∅ o J) l =
      reduceMod (blockedDifferential ∅ o' J) l ∘ₗ E.toLinearMap from LinearMap.ext hE,
    LinearMap.range_comp_of_range_eq_top _ E.range]

/-- The groups of the levels have at most the dimension of the whole. -/
theorem modCount_lineGroup_le
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hsq : blockedDifferential ∅ o J ∘ₗ blockedDifferential ∅ o J = 0)
    (hle : Nat.card D.Generator ≤ n + 2 * finrank (ZMod l)
      (LinearMap.range (reduceMod (blockedDifferential ∅ o J) l)))
    {L : D.Generator → ℤ} (hL : D.IsLevel ∅ L) (b : ℤ) :
    modCount l (lineGroup D ∅ o J L b) ≤ l ^ n := by
  classical
  have : Finite D.Generator := D.finite_generator
  set S : Set D.Generator := {x | L x = b} with hS
  have := Fintype.ofFinite S
  have hentry : ∀ x y : S, o.signedDifferential J (IsBlockedClass D ∅) S (single x 1) y =
      blockedDifferential ∅ o J (single x.1 1) y := fun x y => by
    rw [blockedDifferential_single_apply]
    simp [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, single_apply]
  have hkeep : ∀ x y, blockedDifferential ∅ o J (single x 1) y ≠ 0 → (y ∈ S ↔ x ∈ S) :=
    fun x y hxy => by
      rw [blockedDifferential_single_apply] at hxy
      have : L x = L y := not_not.1 fun hne => hxy (signedCount_eq_zero_of_level_ne o J hL hne)
      rw [hS, mem_ofPred_eq, mem_ofPred_eq, this]
  have hsq' : ∀ v, blockedDifferential ∅ o J (blockedDifferential ∅ o J v) = 0 := fun v =>
    LinearMap.congr_fun hsq v
  have hpart := natCard_part_le (k := ZMod l)
    (D := reduceMod (blockedDifferential ∅ o J) l) (S := S)
    (d := reduceMod (o.signedDifferential J (IsBlockedClass D ∅) S) l)
    (fun x y => by rw [reduceMod_single_apply, reduceMod_single_apply, hentry])
    (fun x y hxy => hkeep x y fun h0 => hxy (by rw [reduceMod_single_apply, h0, Int.cast_zero]))
    (reduceMod_comp_self l hsq') hle
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hcount := natCard_homology_mul_eq l (part_apply_self hentry hkeep hsq')
  refine Nat.le_of_mul_le_mul_right (hcount.trans_le ?_) (pow_pos hl _)
  rw [← pow_add]
  exact Nat.pow_le_pow_right hl hpart

/-- **The bound from one system** at one path with any given generic properties. -/
theorem hasHatBound_of_rank (hk : D.k = 1) (hR : IsRigid D ∅) (A : AnalyticData D)
    (h : ∀ R, A.HoldsForGenericPath R → ∃ J, R J ∧
      ∃ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        Nat.card D.Generator ≤ n + 2 * finrank (ZMod l)
          (LinearMap.range (reduceMod (blockedDifferential ∅ o J) l))) :
    HasHatBound l ⟨D, ∅⟩ n := fun A' => by
  obtain ⟨Good, Good', hG, ⟨t, ht, hd, hGood'⟩, hiso⟩ := hasSameLineGroups_self ⟨D, ∅⟩ hR A A'
  obtain ⟨J, ⟨hJ, hsq⟩, o₀, hle⟩ := h _ (holdsForGenericPath_and A hG (hasBlockedSquareZero hR A))
  refine ⟨t, ht, hd, fun J' hJ' o' L' hL' b => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ := hiso J J'.1 hJ (hGood' J' hJ') o' L' hL'
  rw [← modCount_congr l (hgroup b).some]
  exact modCount_lineGroup_le o (hsq o)
    (hle.trans_eq (by rw [finrank_range_eq_of_systems hk hR o₀ o J])) hL _

/-- **The signed complex modulo a prime** of a diagram with the bound has square zero and homology
of dimension at most `n`. -/
theorem HasHatBound.natCard_le (h : HasHatBound l ⟨D, ∅⟩ n) (hR : IsRigid D ∅)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        reduceMod (blockedDifferential ∅ or J) l ∘ₗ reduceMod (blockedDifferential ∅ or J) l = 0 ∧
          Nat.card D.Generator ≤ n + 2 * finrank (ZMod l)
            (LinearMap.range (reduceMod (blockedDifferential ∅ or J) l)) := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨t, ht, hd, hJ⟩ := holdsForGenericPath_and A (hasBlockedSquareZero hR A) (h A)
  refine ⟨t, ht, hd, fun J hJt or => ?_⟩
  obtain ⟨hsq, hb⟩ := hJ J hJt
  have hsq' : ∀ v, blockedDifferential ∅ or J.1 (blockedDifferential ∅ or J.1 v) = 0 := fun v =>
    LinearMap.congr_fun (hsq or) v
  refine ⟨reduceMod_comp_self l hsq', ?_⟩
  have hL : D.IsLevel ∅ fun _ => (0 : ℤ) := fun _ _ _ _ _ _ _ => by simp
  obtain ⟨g⟩ := FarFloer.Signs.nonempty_lineGroup_addEquiv or J.1 hL 0
  have htop : supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0} = ⊤ := by
    simp [supported_univ]
  have e : (LinearMap.ker (blockedDifferential ∅ or J.1) ⧸ (LinearMap.range
      (blockedDifferential ∅ or J.1)).submoduleOf (LinearMap.ker (blockedDifferential ∅ or J.1))) ≃+
        lineGroup D ∅ or J.1 (fun _ => 0) 0 :=
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (LinearMap.ker (blockedDifferential ∅ or J.1))
      (LinearMap.ker (blockedDifferential ∅ or J.1) ⊓
        supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0}) (by rw [htop, inf_top_eq]))
      (by
        ext v
        simp [Submodule.submoduleOf])).toAddEquiv.trans g
  have hl := (Fact.out : l.Prime).two_le
  have hcount := natCard_homology_mul_eq l hsq'
  refine (Nat.pow_le_pow_iff_right hl).1 (hcount.symm.trans_le ?_)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((modCount_congr l e).trans_le (hb or _ hL 0))

omit [Fact l.Prime] in
/-- **All diagrams with one basepoint of a rational homology sphere have one bound.** -/
theorem HasHatBound.of_isDiagramOf (hends : HasSignedEnds) (hhat : FarFloer.Based.HasHatSignedEnds)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {o : Manifold.Orientation (𝓡 3) M}
    {D₀ : PointedDiagram} (h : HasHatBound l ⟨D₀, ∅⟩ n) (hk₀ : D₀.k = 1) (hD₀ : D₀.IsDiagramOf o)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) : HasHatBound l ⟨D, ∅⟩ n := by
  have hkeep : FarFloer.Signs.IsKeptByRigidMoves fun P r => ¬ HasHatBound l P r :=
    FarFloer.Signs.isKeptByRigidMoves_of_sameLineGroups
      (fun _ _ _ h hQ hP => hQ (hP.of_hasSameLineGroups h)) hends hhat
  have hjoined :
      ReflTransGen MoveStep ⟨D₀, ((∅ : Finset D₀.Surface) : Set D₀.Surface)⟩ ⟨D, ∅⟩ := by
    rw [Finset.coe_empty]
    exact moves_of_areJoined ((moves_connect_pointed_diagrams_proved o).2.2 D₀ D hk₀ hk hD₀ hD
      (hD₀.isAdmissible_of_isRationalHomologySphere hk₀ hM)
      (hD.isAdmissible_of_isRationalHomologySphere hk hM))
  obtain ⟨z, hz, -, hiff⟩ := FarFloer.Signs.exists_rigid_of_moves hkeep
    (isRigid_empty_of_isRationalHomologySphere hM hD₀ hk₀) hjoined
  obtain rfl : z = ∅ := Finset.coe_injective (hz.trans Finset.coe_empty.symm)
  exact not_not.1 fun hn => (hiff n).2 hn h

end FurtherProofs.LensSpaceIntegral
