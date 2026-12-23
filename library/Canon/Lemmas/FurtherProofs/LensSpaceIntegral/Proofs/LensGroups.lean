/-
Lemmas only: the signed hat groups of lens spaces and of the three-sphere.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.LevelRank
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Moves
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.HeegaardFloer.LensTorusSquares
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.CodeDiagram

/-!
# The signed hat groups of lens spaces

The torus diagram of `L(p, q)` has `p` generators, and no class of index one avoids its basepoint,
so every signed hat differential is zero.  Every diagram of a manifold homeomorphic to `L(p, q)`
with one basepoint is joined to it by moves, which keep free levels.  So at generic paths the
signed hat complex of every system of the diagram has the homology `ℤ^p`, and modulo a prime a
homology of dimension `p`.  The three-sphere is the case `p = 1`.

## Main results

* `FurtherProofs.LensSpaceIntegral.holdsForGenericPath_hatGroup_lensSpace`: the groups;
* `FurtherProofs.LensSpaceIntegral.holdsForGenericPath_natCard_lensSpace`: modulo a prime;
* `FurtherProofs.LensSpaceIntegral.holdsForGenericPath_hatGroup_sphere`: the three-sphere.
-/

open Set Function Relation Module Finsupp HeegaardFloer
open FloerAnalysis FloerAnalysis.BP FarFloer FarFloer.Signs FarFloer.LensSpace
open Metric (sphere)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

/-- **The diagram of genus one of a lens space**: `p` generators and no class of index one off the
basepoint. -/
theorem exists_diagram_forall_not_isBlockedClass {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ} (hq : IsCoprime (p : ℤ) q)
    (e : Manifold3.LensSpace p q ≃ₜ M) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧
      Nat.card D.Generator = p ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y), ¬ Signs.IsBlockedClass D ∅ x y φ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := LensTorus.t2Space_lensSpace (p := p) (q := q)
  obtain ⟨u, v, huv⟩ := id hq
  obtain ⟨α, hα⟩ := crossingIndex_surjective ((-v : ℤ) : ZMod p)
  have hvq : ((v : ℤ) : ZMod p) * (q : ZMod p) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) huv
    push_cast at h
    rwa [ZMod.natCast_self, mul_zero, zero_add] at h
  have hα' : crossingIndex α * (q : ZMod p) = -1 := by
    rw [hα]; push_cast; rw [neg_mul, hvq]
  have hunit : IsUnit (crossingIndex α) :=
    .of_mul_eq_one (-(q : ZMod p)) (by rw [mul_neg, hα', neg_neg])
  have hdiag := (LensTorus.isHeegaardDiagram (p := p) (q := q) ⟨u, v, huv⟩).image e
  have hcode := (LensTorus.isCellCode (p := p) (q := q) ⟨u, v, huv⟩ hα').image e.isEmbedding
  rw [Set.image_inter e.injective] at hcode
  obtain ⟨D, hd, w, hk, hDo, hA, hw, hc⟩ := exists_pointedDiagram_of_isCellCode o hdiag
    hcode (isAdmissibleCode_squareBase hunit) one_pos
  refine ⟨D, hk, hDo, hA, ?_⟩
  have : Subsingleton (Fin D.d) := hd ▸ inferInstance
  set circ : Fin p × Bool → Fin D.d := Fin.cast hd ∘ fun _ => 0
  have hgen : ∀ x, IsGenerator circ x ↔ ∃ a, x = {a} := fun x => by
    rw [← Finset.card_eq_one]
    have hall : ∀ s i, (x.filter fun a => circ (a, s) = i) = x := fun s i =>
      Finset.filter_true_of_mem fun a _ => Subsingleton.elim _ _
    exact ⟨fun h => hall false (circ (α, false)) ▸ h false (circ (α, false)),
      fun h s i => by rw [hall, h]⟩
  obtain ⟨edge', B', σ, hread, hone⟩ : ∃ (edge' : Fin p × ZMod 4 → Fin p × ZMod 4)
      (B' : Finset (Fin p × ZMod 4)) (σ : Fin p × ZMod 4 ≃ (Cells.cellPair D).Dart),
      CodeCells.IsReading (Cells.cellPair D) w edge' circ B' σ ∧
      ∀ F a b, HeegaardFloer.IsDomain edge' B' F {a} {b} → a = b := by
    rcases CodeCells.exists_isReading (Cells.cellPair D) hc with ⟨σ, h⟩ | ⟨σ, h⟩
    · exact ⟨_, _, σ, h, fun F a b hF => eq_of_isDomain_singleton hF⟩
    · refine ⟨_, _, σ, h, fun F a b hF =>
        (eq_of_isDomain_singleton (α := α) (φ := F ∘ mirrorCorner) ?_).symm⟩
      have := hF.mirror (mirrorEdge_involutive lensEdge_lensEdge)
      rwa [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at this
  obtain ⟨g, hg⟩ := CodeCells.exists_generators hread
  refine ⟨?_, fun x y φ hφ => ?_⟩
  · rw [← Nat.card_congr g]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun a : Fin p => (⟨{a}, (hgen _).2 ⟨a, rfl⟩⟩ : {x // IsGenerator circ x}))
      ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun x => ?_⟩)).symm.trans
        (Nat.card_fin p)
    obtain ⟨a, ha⟩ := (hgen x.1).1 x.2
    exact ⟨a, Subtype.ext ha.symm⟩
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  obtain rfl := hφ.1 μ hμ
  obtain ⟨⟨x, hx⟩, rfl⟩ := g.surjective x
  obtain ⟨⟨y, hy⟩, rfl⟩ := g.surjective y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfw : ∀ i, f (D.w i) = 0 := (hf.isWFree_iff fun i => D.w_notMem i).1 hφ.2.1
  have hF := CodeCells.isDomain_code hread hg hf
    (by simpa [hw] using hfw (Fin.cast hk.symm 0))
  obtain ⟨a, rfl⟩ := (hgen x).1 hx
  obtain ⟨b, rfl⟩ := (hgen y).1 hy
  obtain rfl := hone _ a b hF
  have hzero : EqOn f (fun _ => (0 : ℤ)) (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    fun r hr => hDo.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hM)
      (hf.isPeriodicDomain
        (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
        (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed)
        (by rintro _ ⟨i, rfl⟩; exact hfw i)) r hr
  have h := D.maslovIndex_eq_measures _ _ hμ hf
  rw [eulerMeasure_congr hzero, pointMeasure_congr hzero] at h
  have hpoint : pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (fun _ => (0 : ℤ)) =
      fun _ => 0 := funext fun r => by simp [pointMeasureAt]
  simp [eulerMeasure, regionValue, pointMeasure, hpoint] at h

/-- A diagram with one basepoint of a rational homology sphere is rigid without further points. -/
theorem isRigid_empty_of_isRationalHomologySphere {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {D : PointedDiagram} (h : D.IsDiagramOf o) (hk : D.k = 1) :
    IsRigid D (∅ : Finset D.Surface) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact ⟨fun _ _ => Finset.sum_empty, fun _ hP _ =>
    h.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hM) hP⟩

/-- **The signed hat groups of a lens space are free of rank `p`**: for all data of a diagram with
one basepoint and at generic paths, every system of orientations has them. -/
theorem holdsForGenericPath_hatGroup_lensSpace
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) (e : Manifold3.LensSpace p q ≃ₜ M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {o : Manifold.Orientation (𝓡 3) M}
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf o) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        Nonempty (lineGroup D ∅ or J (fun _ => 0) 0 ≃+ (Fin p → ℤ)) := by
  obtain ⟨D₀, hk₀, hD₀, hA₀, hcard, hnone⟩ :=
    exists_diagram_forall_not_isBlockedClass hq e hM o
  have hfree : HasFreeLevels ⟨D₀, ∅⟩ p := hasFreeLevels_of_forall_not_isBlockedClass hnone hcard
  have hkeep : IsKeptByRigidMoves fun P r => ¬ HasFreeLevels P r :=
    isKeptByRigidMoves_of_sameLineGroups
      (fun _ _ _ h hQ hP => hQ (hP.of_hasSameLineGroups h)) hends hhat
  have hjoined : ReflTransGen MoveStep ⟨D₀, ((∅ : Finset D₀.Surface) : Set D₀.Surface)⟩ ⟨D, ∅⟩ := by
    rw [Finset.coe_empty]
    exact moves_of_areJoined ((moves_connect_pointed_diagrams_proved o).2.2 D₀ D hk₀ hk hD₀ hD hA₀
      (hD.isAdmissible_of_isRationalHomologySphere hk hM))
  obtain ⟨z, hz, -, hiff⟩ :=
    exists_rigid_of_moves hkeep (isRigid_empty_of_isRationalHomologySphere hM hD₀ hk₀) hjoined
  obtain rfl : z = ∅ := Finset.coe_injective (hz.trans Finset.coe_empty.symm)
  obtain ⟨t, ht, hd, hgen⟩ := not_not.1 (fun hn => (hiff p).2 hn hfree) A
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  obtain ⟨m, hm, hgroup⟩ := hgen J hJ or (fun _ => 0) fun _ _ _ _ _ _ _ => by simp
  have hm0 : ∀ b, b ≠ 0 → m b = 0 := fun b hb => by
    by_contra hne
    have : IsEmpty ↥{x : D.Generator | (0 : ℤ) = b} := ⟨fun x => hb x.2.symm⟩
    have := Nat.pos_of_ne_zero hne
    have : Nontrivial (Fin (m b) → ℤ) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h ⟨0, this⟩)⟩⟩
    have : Subsingleton (lineGroup D ∅ or J.1 (fun _ => 0) b) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact not_subsingleton (Fin (m b) → ℤ) (hgroup b).some.symm.toEquiv.subsingleton
  have : (m.sum fun _ n => n) = m 0 :=
    Finset.sum_eq_single 0 (fun b _ hb => hm0 b hb) fun h => Finsupp.notMem_support_iff.1 h
  rw [hm] at this
  exact this ▸ hgroup 0

/-- Two generic properties hold together. -/
theorem holdsForGenericPath_and {D : PointedDiagram} (A : AnalyticData D)
    {P Q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨t, ht, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool) (P := fun i => cond i P Q)
    (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨t, ht, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} [NeZero p] {q : ℤ}
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- **The signed hat complex of a lens space** has square zero and homology free of rank `p`, for
all data of a diagram with one basepoint, at generic paths and for every system. -/
theorem holdsForGenericPath_homology_lensSpace (hends : HasSignedEnds)
    (hhat : Based.HasHatSignedEnds) (hq : IsCoprime (p : ℤ) q)
    (e : Manifold3.LensSpace p q ≃ₜ M) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        (∀ v, blockedDifferential ∅ or J (blockedDifferential ∅ or J v) = 0) ∧
          Nonempty ((LinearMap.ker (blockedDifferential ∅ or J) ⧸
            (LinearMap.range (blockedDifferential ∅ or J)).submoduleOf
              (LinearMap.ker (blockedDifferential ∅ or J))) ≃+ (Fin p → ℤ)) := by
  obtain ⟨t, ht, hd, h⟩ := holdsForGenericPath_and A
    (hasBlockedSquareZero (isRigid_empty_of_isRationalHomologySphere hM hD hk) A)
    (holdsForGenericPath_hatGroup_lensSpace hends hhat hq e hM hk hD A)
  refine ⟨t, ht, hd, fun J hJ or => ⟨LinearMap.congr_fun ((h J hJ).1 or), ?_⟩⟩
  obtain ⟨f⟩ := (h J hJ).2 or
  obtain ⟨g⟩ := nonempty_lineGroup_addEquiv or J.1 (z := ∅) (L := fun _ => 0)
    (fun _ _ _ _ _ _ _ => by simp) 0
  have htop : supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0} = ⊤ := by
    simp [supported_univ]
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (LinearMap.ker
    (blockedDifferential ∅ or J.1)) (LinearMap.ker (blockedDifferential ∅ or J.1) ⊓
      supported ℤ ℤ {x : D.Generator | (fun _ => (0 : ℤ)) x = 0}) (by rw [htop, inf_top_eq]))
    ?_).toAddEquiv.trans (g.trans f)⟩
  ext v
  simp [Submodule.submoduleOf]

/-- **The signed complex of a lens space modulo a prime** has square zero and homology of
dimension `p`. -/
theorem holdsForGenericPath_natCard_lensSpace (hends : HasSignedEnds)
    (hhat : Based.HasHatSignedEnds) (hq : IsCoprime (p : ℤ) q)
    (e : Manifold3.LensSpace p q ≃ₜ M) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) (A : AnalyticData D) (l : ℕ) [Fact l.Prime] :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        reduceMod (blockedDifferential ∅ or J) l ∘ₗ reduceMod (blockedDifferential ∅ or J) l = 0 ∧
          Nat.card D.Generator = p + 2 * finrank (ZMod l)
            (LinearMap.range (reduceMod (blockedDifferential ∅ or J) l)) := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨t, ht, hd, h⟩ := holdsForGenericPath_homology_lensSpace hends hhat hq e hM hk hD A
  refine ⟨t, ht, hd, fun J hJ or => ?_⟩
  obtain ⟨hsq, ⟨f⟩⟩ := h J hJ or
  exact ⟨reduceMod_comp_self l hsq, natCard_eq_add_two_mul_finrank_of_addEquiv l hsq f⟩

/-- **The three-sphere**: at generic paths the signed hat complex of every system squares to zero
and has homology free of rank one. -/
theorem holdsForGenericPath_hatGroup_sphere (hends : HasSignedEnds)
    (hhat : Based.HasHatSignedEnds) (hk : D.k = 1)
    (hD : D.IsDiagramOf (Manifold.sphereOrientation 3)) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      ∀ or : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        (∀ v, blockedDifferential ∅ or J (blockedDifferential ∅ or J v) = 0) ∧
          Nonempty ((LinearMap.ker (blockedDifferential ∅ or J) ⧸
            (LinearMap.range (blockedDifferential ∅ or J)).submoduleOf
              (LinearMap.ker (blockedDifferential ∅ or J))) ≃+ (Fin 1 → ℤ)) := by
  obtain ⟨g⟩ := Manifold3.ComplexSphere.nonempty_homeomorph_real_sphere
  have h : IsHomeomorph (Manifold3.LensSpace.mk 1 0) :=
    isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_quotient_mk', fun x y hxy => by
      obtain ⟨k, h₀, h₁⟩ := (Quotient.eq (r := Manifold3.lensSetoid 1 0)).1 hxy
      refine Manifold3.ComplexSphere.ext ?_ ?_ <;> simp_all⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact holdsForGenericPath_homology_lensSpace hends hhat isCoprime_one_left
    (h.homeomorph.symm.trans g) (isRationalHomologySphere_of_homeomorph_sphere
      (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) hk hD A

end FurtherProofs.LensSpaceIntegral
