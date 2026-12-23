/-
Lemmas only: signed triangles in the cyclic order cancel the transposed matching of a thin triple.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.StageDual
import Canon.Lemmas.FloerTheory.Invariance.Dual.Transpose
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TriangleMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TurnedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.ChangedCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.GuardedSetting

/-!
# Turned matchings

Let the three families of a thin triple be read in the cyclic order, so that the fixed family comes
last and the generator of the two others stands in the first corner.  Triangles with that corner
lead from the generators of the last pair to those of the first one, and the transposed map cancels
the matching of the triple, for all regular paths near the complex structure that make the generator
a signed cycle and for one regular family of structures.

## Main results

* `FurtherProofs.ContactClass.IsThinTriple.exists_nhds_forall_isMatching_turned`: the matching.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerTheory FloerTheory.Differences
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed convolve)
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerTheory.TriangleLevels (signedDiscs signedTriangles)
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The domains of discs make antichains in the other order** too. -/
theorem hasDomainAntichain_dual {D : PointedDiagram} {S : Set D.Generator}
    (h : HasDomainAntichain D S) : HasDomainAntichain (Duality.dual D) (dualSet D S) := by
  have hoff : offCurves (range ∘ D.upper) (range ∘ D.lower) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := congrArg compl (union_comm _ _)
  have hμ : ∀ {x y : (Duality.dual D).Generator} {φ : Cls D.upper D.lower x y} {μ : ℤ},
      IsMaslovIndex (range ∘ D.upper) (range ∘ D.lower) φ μ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Duality.classEquiv φ) μ :=
    fun {_ _ φ _} hφ => (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_upper
      D.isCurveFamily_lower (Duality.crosses_symm D.crosses) φ _).2 hφ
  have hd : ∀ {x y : (Duality.dual D).Generator} {φ : Cls D.upper D.lower x y}
      {f : D.Surface → ℤ}, IsDomain (range ∘ D.upper) (range ∘ D.lower) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (Duality.classEquiv φ) f :=
    fun {_ _ φ _} hφ p hp n =>
      (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hφ p (hoff ▸ hp) n)
  intro x hx y hy φ φ' f f' μ h₁ h₂ h₃ h₄ hw hle q hq
  exact h (Duality.dualGenerator D y) hy (Duality.dualGenerator D x) hx _ _ f f' μ (hμ h₁) (hμ h₂)
    (hd h₃) (hd h₄) hw (fun p hp => hle p (hoff ▸ hp)) q (hoff ▸ hq)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {m : Fin D.k}
  {θ : D.Generator 1 2} {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {E : Type*}
  {e : S ⊕ (E ⊕ E) ≃ S'} {Q : Set D.Surface}

/-- **Signed triangles in the cyclic order cancel the transposed matching** of the hat complexes. -/
theorem IsThinTriple.exists_nhds_forall_isMatching_turned [Finite E]
    (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1) :
    ∃ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
      ∀ L : Fin 3 → Fin 3 → D.PathOn, L 1 2 ∈ O → L 2 0 ∈ O → L 1 0 ∈ O →
        Δ.IsRegularPath 3 1 2 (by decide) (L 1 2) → Δ.IsRegularPath 3 2 0 (by decide) (L 2 0) →
        Δ.IsRegularPath 3 1 0 (by decide) (L 1 0) → ∃ K, Δ.IsRegularFamily 3 L 1 2 0 K ∧
          ∀ {oab : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 2 (by decide)).IsPath P}
              (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
            {obc : CoherentOrientation {P : D.PathOn | (Δ.pairData 2 0 (by decide)).IsPath P}
              (torus (range ∘ D.curve 2)) (torus (range ∘ D.curve 0))}
            {oac : CoherentOrientation {P : D.PathOn | (Δ.pairData 1 0 (by decide)).IsPath P}
              (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 0))} {𝒦 : Set D.FamilyOn}
            {G : Set (D.Generator 1 2)}
            (τ : TriangleOrientation oab obc oac (L 1 2) (L 2 0) (L 1 0) 𝒦 G), K ∈ 𝒦 →
            τ.degree θ = 0 → (∀ y k, signedDiscs oab (L 1 2) (D.w m) θ y k = 0) →
            IsMatching e
              (fun x y => signedDiscs oac (L 1 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1))
              (fun x y => signedDiscs obc (L 2 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1))
              (fun x v =>
                signedTriangles τ K (D.w m) θ (swapGenerator v.1) (swapGenerator x.1))
              Flavour.hat := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hQoff : Q ⊆ offCurves (range ∘ D.curve 0) (range ∘ D.curve 2) := fun p hp =>
    mem_offCurves_of_notMem (h.notMem p hp 0) (h.notMem p hp 2)
  have hac : HasDomainAntichain (D.pair 0 2 h02) S' := h.guard.hasDomainAntichain hQoff
  -- one triangle at the partners, and units along the lenses
  obtain ⟨O, hO, hcard⟩ := TriangleLevels.exists_nhds_forall_card_levelTriangle_zero Δ h01 h12 h02
    (by decide) hp hp' m hk (y := θ) (R := fun x v => ∃ x' : S, x = x'.1 ∧ v = (e (.inl x')).1)
    (fun x v ⟨x', hx, hv⟩ => hx ▸ hv ▸ h.small x')
  have hO' := inter_mem hO (eventually_nhdsWithin_iff.1 (eventually_all.2 h.unit))
  have hrev := (Duality.continuous_reversePath (X := SymmetricProductSpace D.Surface D.d)
    𝓘(ℝ, Fin D.d → ℂ)).tendsto (complexStructurePath (d := D.d) _)
  refine ⟨_, inter_mem hO (hrev hO'), fun L ⟨h₁O, _⟩ ⟨_, h₂O, h₂u⟩ ⟨_, h₃O, _⟩ r₁ r₂ r₃ => ?_⟩
  let J : Fin 3 → Fin 3 → D.PathOn := fun a b =>
    if a = 1 then L 1 2 else if b = 1 then fun s => L 1 0 (1 - s) else fun s => L 2 0 (1 - s)
  have p₁ := isNearlySymmetricPathFor_reverse Δ r₃.path
  have p₃ := isNearlySymmetricPathFor_reverse Δ r₂.path
  obtain ⟨K₀, hK₀, hone⟩ := hcard (J 0 1) h₃O (J 1 2) h₁O (J 0 2) h₂O p₁ r₁.path p₃
    (Δ.IsRegularFamily 3 J 0 1 2)
    (holdsForGenericTriangleFamily_isRegularFamily h01 h12 h02 hp hp' p₁ r₁.path p₃)
  -- the same triangles in the cyclic order
  have pos : ∀ {a b : Fin 3} {hab : a ≠ b} {P : D.PathOn} (_ : Δ.IsRegularPath 3 a b hab P)
      {T : Set (D.Generator a b)}, IsClassClosed (D.pair a b hab) T →
      FurtherTheory.FloerNaturality.HasPositiveIndexOn D P T := fun r _ hT =>
    ⟨fun φ => hT _ _ ⟨φ⟩, fun _ φ => (FurtherTheory.FloerNaturality.hasPositiveIndexOn_univ
      (r.hasPositiveIndex hp hp')).one_le trivial φ⟩
  have hS := isClassClosed_swap h01 h.isClassClosed
  have hS' := isClassClosed_swap h02 h.isClassClosed'
  have H : IsTriangleSetting Δ J S univ S' :=
    { ne := ⟨h01, h12, h02⟩
      one := hk
      path₁ := p₁
      path₂ := r₁.path
      path₃ := p₃
      positive₁ := hasPositiveIndexOn_reverse h01.symm (pos r₃ hS)
      positive₂ := pos r₁ fun _ _ _ => Iff.rfl
      positive₃ := hasPositiveIndexOn_reverse h02.symm (pos r₂ hS')
      triangles := fun x hx y _ v hv => h.antichain_triangles x hx y v hv }
  obtain ⟨K₁, hK₁, c₁⟩ := exists_isRegularFamily_turn (m := m) H hp hp' hK₀
  obtain ⟨K, hK, c₂⟩ := exists_isRegularFamily_turn (m := m) H.turn hp hp' hK₁
  have hcount : ∀ (x : S) (v : S'), Nat.card (MinusTriangle.LevelTriangle (D.curve 1) (D.curve 2)
      (D.curve 0) (D.w m) K θ (swapGenerator v.1) (swapGenerator x.1) 0) =
      Nat.card (MinusTriangle.LevelTriangle (D.curve 0) (D.curve 1) (D.curve 2) (D.w m) K₀
        x.1 θ v.1 0) := fun x v =>
    (c₂ (swapGenerator v.1) v.2 x.1 x.2 (swapGenerator θ) trivial).trans
      (c₁ x.1 x.2 θ trivial v.1 v.2)
  replace hK : Δ.IsRegularFamily 3 L 1 2 0 K := by
    have e₁ : turnPaths (turnPaths J 2) 1 1 2 = L 1 2 := by simp [J, turnPaths]
    have e₂ : turnPaths (turnPaths J 2) 1 2 0 = L 2 0 := by simp [J, turnPaths]
    have e₃ : turnPaths (turnPaths J 2) 1 1 0 = L 1 0 := by simp [J, turnPaths]
    rwa [MultiAnalyticData.IsRegularFamily, e₁, e₂, e₃] at hK
  refine ⟨K, hK, fun {oab obc oac 𝒦 G} τ hK𝒦 hdeg hzero => ?_⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨-, T₀, -, hfam₀⟩ := id hK₀
  have : Finite (D.Generator 1 0) := (D.pair 1 0 h01.symm).finite_generator
  have : Finite (D.Generator 2 0) := (D.pair 2 0 h02.symm).finite_generator
  set f : S → S' → ℤ → ℤ := fun x v =>
    signedTriangles τ K (D.w m) θ (swapGenerator v.1) (swapGenerator x.1)
  set c : S → S → ℤ → ℤ := fun x y =>
    signedDiscs oac (L 1 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1)
  set c' : S' → S' → ℤ → ℤ := fun x y =>
    signedDiscs obc (L 2 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1) with hc'
  have hanti := fun (x : S) (v : S') => H.turn.turn.triangles θ trivial (swapGenerator v.1) v.2
    (swapGenerator x.1) x.2
  -- the discs of the last pair in the other order
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := Δ.pairData 2 0 h02.symm) obc
  obtain ⟨turn, -, hturn⟩ := exists_turnedTamed (D.pair 0 2 h02)
  obtain ⟨σ, hσ⟩ := hturn õ (L 2 0)
    (FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData 2 0 h02.symm) r₂.path) m S'
  have hcount' : ∀ x y n, tamedCount (turn õ) m (fun s => L 2 0 (1 - s)) S' x y n =
      σ y * c' x y n := fun x y n => (hσ x y n).1.trans (congrArg _ (finsum_congr fun t =>
        FarFloer.Signs.diskSign_eq_of_sign_eq (o := obc) (o' := õ) r₂.path
          (FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData 2 0 h02.symm) r₂.path)
          (fun r b hr hb => hõ _ _ r b r₂.path hr hb) _))
  have hreg : (D.pair 0 2 h02).IsMinusRegular 3 fun s => L 2 0 (1 - s) :=
    fun x y φ u ⟨_, hW, _, hhol⟩ hne => r₂.regular_reverse p₃ x y u ⟨hW, hhol⟩
      (exists_apply_ne_apply (Or.inl hW.1) hne)
  -- counts of triangles are those of the given order
  have htri : ∀ x v, f x v 0 ≠ 0 → Nonempty (MinusTriangle.LevelTriangle (D.curve 0) (D.curve 1)
      (D.curve 2) (D.w m) K₀ x.1 θ v.1 0) := fun x v hne => by
    have := TriangleLevels.finite_levelTriangle_of_antichain Δ h12 h02.symm h01.symm hp hp' r₁ r₂ r₃
      hK hk m (hanti x v) 0
    have := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hne
    exact (Nat.card_ne_zero.1 (hcount x v ▸ Nat.card_ne_zero.2 ⟨this, inferInstance⟩)).1
  have hcyc := not_transGen_step_zero Δ h01 h12 h02 m (J := fun s => L 2 0 (1 - s)) p₃ hfam₀
    h.notMem h.basepoint_mem h.loops e (f := fun x v n => if n = 0 then f x v 0 else 0) (c' := c')
    (fun x v n hne => by
      obtain rfl : n = 0 := by_contra fun h0 => hne (if_neg h0)
      exact htri x v fun h0 => hne ((if_pos rfl).trans h0))
    (fun x y n hne => DiscLevels.nonempty_of_weightCount_ne_zero (hcount' x y n ▸
      mul_ne_zero (σ y).isUnit.ne_zero hne)) h.small_class h.lens Subset.rfl Subset.rfl
    h.eq_of_domain hk h.guard
  refine ⟨fun x y n hn => DiscLevels.weightCount_of_neg
      (nonneg_of_disc (Δ.pairData 1 0 h01.symm) r₃.path m) _ _ hn,
    fun x y n hn => DiscLevels.weightCount_of_neg
      (nonneg_of_disc (Δ.pairData 2 0 h02.symm) r₂.path m) _ _ hn, fun x v n hn => ?_, ?_, ?_,
    fun x => TriangleLevels.isUnit_signedTriangles_zero Δ h12 h02.symm h01.symm hp hp' m r₁ r₂ r₃ hK
      τ hK𝒦 ((hcount x (e (.inl x))).trans (hone x.1 (e (.inl x)).1 ⟨x, rfl, rfl⟩)),
    fun q => isUnit_of_mul_isUnit_right (hcount' _ _ 0 ▸ h₂u p₃ q hreg (turn õ)),
    Or.inr ⟨(finite_singleton (0 : ℤ)).bddBelow, fun a ha => hcyc a
      (Relation.TransGen.mono (fun a b h' => h'.imp_right fun hne => ?_) _ _ ha)⟩⟩
  · by_contra h'
    obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero h'
    exact hn.not_ge (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) t.2).1
  · funext x y n
    have h₀ := convolve_signedDiscs_self_eq_zero (D := D.pair 2 0 h02.symm)
      (Δ.pairData 2 0 h02.symm) hk r₂.path m obc r₂.isMinusRegular (fun _ h => h) hS'
      (hasDomainAntichain_dual hac)
    exact (FurtherProofs.FloerNaturality.convolve_swap (toDualSet (D.pair 0 2 h02) S')
      (x := toDualSet (D.pair 0 2 h02) S' y) (y := toDualSet (D.pair 0 2 h02) S' x)
      (fun _ _ => rfl) (fun _ _ => rfl) n).trans (congrFun (congrFun (congrFun h₀ _) _) n)
  · funext x v n
    have hL : convolve (signedDiscs obc (L 2 0) (D.w m))
          (fun y' v' => signedTriangles τ K (D.w m) θ y' v') (swapGenerator v.1)
          (swapGenerator x.1) n =
        convolve (fun θ' v' => signedTriangles τ K (D.w m) θ' (swapGenerator v.1) v')
          (signedDiscs oac (L 1 0) (D.w m)) θ (swapGenerator x.1) n := by
      have hL := TriangleLevels.signedLeibniz_of_antichain (y := swapGenerator v.1)
        (v := swapGenerator x.1) Δ h12 h02.symm h01.symm hp hp' r₁ r₂ r₃ hK hk m h.antichain_middle
        (fun _ _ _ => Iff.rfl) (hasDomainAntichain_dual hac) hS'
        (hasDomainAntichain_dual h.antichain) hS
        (fun x _ y hy v hv => H.turn.turn.triangles x trivial y hy v hv) (mem_univ θ) v.2 x.2 τ
        hK𝒦 n
      have hone : (-1 : ℤ) ^ (τ.degree θ).val = 1 := by rw [hdeg, ZMod.val_zero, pow_zero]
      refine Eq.trans ?_ hL
      exact (right_eq_add.2 (finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ =>
        mul_eq_zero_of_left (hzero y k) _)).trans
          (congrArg (_ + ·) ((one_mul _).symm.trans (congrArg (· * _) hone.symm)))
    have h₁ := convolve_subtype (S := swapGenerator ⁻¹' S') (a := signedDiscs obc (L 2 0) (D.w m))
      (b := fun (y' : D.Generator 2 0) (x' : D.Generator 1 0) =>
        signedTriangles τ K (D.w m) θ y' x') (x := swapGenerator v.1) (z := swapGenerator x.1)
      (n := n) (fun y hy k => Or.inl <| by_contra fun h' =>
        (DiscLevels.nonempty_of_weightCount_ne_zero h').elim fun t =>
          hy ((hS' (swapGenerator v.1) y ⟨t.1.1.1⟩).1 v.2))
    have h₂ := convolve_subtype (S := swapGenerator ⁻¹' S)
      (a := fun (θ' : D.Generator 1 2) (x' : D.Generator 1 0) =>
        signedTriangles τ K (D.w m) θ' (swapGenerator v.1) x')
      (b := signedDiscs oac (L 1 0) (D.w m)) (x := θ) (z := swapGenerator x.1) (n := n)
      (fun y hy k => Or.inr <| by_contra fun h' =>
        (DiscLevels.nonempty_of_weightCount_ne_zero h').elim fun t =>
          hy ((hS y (swapGenerator x.1) ⟨t.1.1.1⟩).2 x.2))
    exact (FurtherProofs.FloerNaturality.convolve_swap (toDualSet (D.pair 0 2 h02) S')
      (fun _ _ => rfl) (fun _ _ => rfl) n).trans ((h₁.symm.trans hL).trans (h₂.trans
        (FurtherProofs.FloerNaturality.convolve_swap (toDualSet (D.pair 0 1 h01) S)
          (fun _ _ => rfl) (fun _ _ => rfl) n).symm))
  · rcases a with x | q
    exacts [ne_of_eq_of_ne (if_pos (c := (0 : ℤ) = 0) (e := (0 : ℤ)) rfl) hne, hne]

end FurtherProofs.ContactClass

end
