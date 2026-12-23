/-
The pairing with the first Chern class is bounded by the coefficients on one family of circles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinAdmissible.Additive
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.ChernPairingUnique

/-!
# A bound for the pairing on one surface

Let a surface `X` lie in the manifold so that a map to the circle which lifts on `X` lifts on the
whole manifold, as on a Heegaard surface, and fix a family of cuts of `X`.  A map to the circle
which on `X` is, up to a real exponential, that of an integral combination of the cut functions
has the coefficients of the combination; the value of a class on it depends only on them and is
additive.  So for one class the pairing with every domain is at most a constant times the sum of
the absolute values of the coefficients, whatever the two families of the diagram are.

## Main definitions

* `FloerAnalysis.SpinAdmissible.HasCoefficient`: the coefficients of a map to the circle.
* `FloerAnalysis.SpinAdmissible.LiftsFromSurface`: maps which lift on the surface lift.

## Main results

* `FloerAnalysis.SpinAdmissible.liftsFromSurface_of_isHeegaardSplitting`
* `FloerAnalysis.SpinAdmissible.hasCoefficient_of_isDual`: the coefficients of a dual map.
* `FloerAnalysis.SpinAdmissible.exists_forall_chernPairing_eq`: the pairing is linear.
* `FloerAnalysis.SpinAdmissible.exists_forall_abs_chernPairing_le`: the bound.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinAdmissible

open FurtherProofs.RationalSurgery
open HeegaardFloer HeegaardFloer.HasChernPairing Manifold3 _root_.SeibergWitten
  FurtherProofs.RationalSurgery.SeibergWitten FloerAnalysis.Isotopy

/-- Numbers with one class modulo integers have one image on the circle. -/
theorem exp_eq_of_coe_eq {a b : ℝ} (h : (a : AddCircle (1 : ℝ)) = b) :
    Circle.exp (2 * π * a) = Circle.exp (2 * π * b) := by
  simpa [AddCircle.toCircle_apply_mk] using congrArg (AddCircle.toCircle (T := (1 : ℝ))) h

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {J K : Type*} [Fintype J]
  [Fintype K] {ι : X → M} {F : CutFamily X J}

/-- The map `θ` to the circle has the coefficients `v` along the cuts `F` of the surface placed
by `ι`: there it is the class of their combination, up to a real exponential. -/
def HasCoefficient (ι : X → M) (F : CutFamily X J) (θ : M → ℂ) (v : J → ℤ) : Prop :=
  ∃ g : C(X, ℝ), ∀ x, θ (ι x) = Circle.exp (2 * π * (g x + F.combo v x))

/-- A map to the circle which lifts on the surface placed by `ι` lifts on the whole manifold. -/
def LiftsFromSurface (ι : X → M) : Prop :=
  ∀ θ : M → ℂ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
    (∃ g : C(X, ℝ), ∀ x, θ (ι x) = Circle.exp (2 * π * g x)) →
      ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = Complex.exp (2 * π * f x * Complex.I)

/-- The surface of a Heegaard splitting has this property. -/
theorem liftsFromSurface_of_isHeegaardSplitting [T2Space M] {n : ℕ} {H₁ H₂ : Set M}
    (h : IsHeegaardSplitting n H₁ H₂) (hι : Topology.IsEmbedding ι) (hS : range ι = H₁ ∩ H₂) :
    LiftsFromSurface ι := by
  rintro θ hθ hθ1 ⟨g, hg⟩
  have hext : ∀ x, Function.extend ι g 0 (ι x) = g x := fun x => hι.injective.extend_apply _ _ x
  refine exists_lift_of_isHeegaardSplitting h hθ hθ1 (F := Function.extend ι g 0) ?_ ?_
  · rw [← hS, continuousOn_iff_continuous_domRestrict]
    refine (g.continuous.comp hι.toHomeomorph.symm.continuous).congr fun y => ?_
    obtain ⟨x, hx⟩ := y.2
    have hy : hι.toHomeomorph.symm y = x :=
      hι.toHomeomorph.symm_apply_eq.2 (Subtype.ext hx.symm)
    show g (hι.toHomeomorph.symm y) = Function.extend ι g 0 y
    rw [hy, ← hx, hext]
  · rw [← hS]
    rintro _ ⟨x, rfl⟩
    rw [hext]
    exact hg x

omit [TopologicalSpace M] in
/-- Coefficients carried to a family whose combination differs by a real function. -/
theorem HasCoefficient.of_coe_eq {F' : CutFamily X K} {θ : M → ℂ} {v : K → ℤ} {v' : J → ℤ}
    (h : HasCoefficient ι F' θ v) (g : C(X, ℝ))
    (hg : ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) = ((g x + F.combo v' x : ℝ) : AddCircle (1 : ℝ)))
      :
    HasCoefficient ι F θ v' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f + g, fun x => (hf x).trans ?_⟩
  rw [exp_eq_of_coe_eq (a := f x + F'.combo v x) (b := (f + g) x + F.combo v' x) ?_]
  rw [AddCircle.coe_add, hg, ← AddCircle.coe_add, ContinuousMap.add_apply, add_assoc]

omit [TopologicalSpace M] in
/-- The coefficients of a product are the sums. -/
theorem HasCoefficient.mul {θ θ' : M → ℂ} {v v' : J → ℤ} (h : HasCoefficient ι F θ v)
    (h' : HasCoefficient ι F θ' v') : HasCoefficient ι F (fun x => θ x * θ' x) (v + v') := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g + g', fun x => ?_⟩
  show θ (ι x) * θ' (ι x) = _
  rw [hg, hg', ← Circle.coe_mul, ← Circle.exp_add, ContinuousMap.add_apply]
  congr 2
  simp [CutFamily.combo, add_mul, Finset.sum_add_distrib]
  ring

omit [TopologicalSpace M] in
/-- The coefficients of the conjugate are the negatives. -/
theorem HasCoefficient.conj {θ : M → ℂ} {v : J → ℤ} (h : HasCoefficient ι F θ v) :
    HasCoefficient ι F (fun x => starRingEnd ℂ (θ x)) (-v) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨-g, fun x => ?_⟩
  show starRingEnd ℂ (θ (ι x)) = _
  rw [hg, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 2
  simp [CutFamily.combo, Finset.sum_neg_distrib]
  ring

variable {d : ℕ} {H₁ H₂ : Set M} {α β : Fin d → Circle → M} {φ : M → ℤ} {θ : M → ℂ}

/-- **The coefficients of a dual map.**  If the value of a periodic lift of cuts of the surface
along the lower and the upper circles is the domain, a map dual to the domain has minus the
coefficients of the lift on the first family and its coefficients on the second. -/
theorem hasCoefficient_of_isDual (hι : Continuous ι) (hS : ∀ x, ι x ∈ H₁ ∩ H₂)
    {G : CutFamily X K} (hA : ∀ x, ι x ∈ circleSet α ↔ x ∈ F.union)
    (hB : ∀ x, ι x ∈ circleSet β ↔ x ∈ G.union)
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c)
    (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1) (hd : IsDual H₁ H₂ α β φ θ) {b : Set X}
    {n : J → ℤ} {m : K → ℤ} {L : C(X, ℝ)} (hL : IsPeriodicLift F G b n m L)
    (hv : ∀ x ∉ F.union ∪ G.union, liftValue F G n m L x = φ (ι x)) :
    HasCoefficient ι F θ (-n) ∧ HasCoefficient ι G θ m := by
  classical
  obtain ⟨f₁, f₂, hc₁, hc₂, e₁, e₂, ej⟩ := exists_surface_lifts hd
  -- the lift off the crossings
  let h : X → ℝ := fun x =>
    if x ∈ F.union then f₂ (ι x) + L x - G.combo m x else f₁ (ι x) + F.combo n x
  have hagree : ∀ x ∉ F.union ∪ G.union,
      f₁ (ι x) + F.combo n x = f₂ (ι x) + L x - G.combo m x := by
    intro x hx
    have h1 := ej (ι x) ⟨hS x, fun h => hx (h.imp (hA x).1 (hB x).1)⟩
    rw [← hv x hx, liftValue] at h1
    linarith
  have hoffA : ∀ x ∉ F.union, ι x ∈ (H₁ ∩ H₂) \ circleSet α := fun x hx =>
    ⟨hS x, fun h => hx ((hA x).1 h)⟩
  have hoffB : ∀ x ∉ G.union, ι x ∈ (H₁ ∩ H₂) \ circleSet β := fun x hx =>
    ⟨hS x, fun h => hx ((hB x).1 h)⟩
  have hcA : ContinuousOn (fun x => f₁ (ι x) + F.combo n x) F.unionᶜ := fun x hx =>
    ((hc₁.comp hι.continuousOn hoffA) x hx).add
      (F.continuousAt_combo_of_notMem n hx).continuousWithinAt
  have hcB : ContinuousOn (fun x => f₂ (ι x) + L x - G.combo m x) G.unionᶜ := fun x hx =>
    (((hc₂.comp hι.continuousOn hoffB) x hx).add L.continuous.continuousWithinAt).sub
      (G.continuousAt_combo_of_notMem m hx).continuousWithinAt
  have hh : ContinuousOn h (univ \ (F.union ∩ G.union)) := by
    intro x hx
    by_cases hxA : x ∈ F.union
    · have hxB : x ∉ G.union := fun h => hx.2 ⟨hxA, h⟩
      refine (continuousWithinAt_inter (G.isClosed_union.isOpen_compl.mem_nhds hxB)).1 ?_
      refine ((hcB x hxB).mono inter_subset_right).congr (fun y hy => ?_) (if_pos hxA)
      by_cases hyA : y ∈ F.union
      · exact if_pos hyA
      · exact (if_neg hyA).trans (hagree y fun h => h.elim hyA hy.2)
    · refine (continuousWithinAt_inter (F.isClosed_union.isOpen_compl.mem_nhds hxA)).1 ?_
      exact ((hcA x hxA).mono inter_subset_right).congr (fun y hy => if_neg hy.2) (if_neg hxA)
  let Θ : X → ℂ := fun x =>
    θ (ι x) * (AddCircle.toCircle (F.combo n x : AddCircle (1 : ℝ)) : ℂ)
  have hΘ : Continuous Θ := (hθ.comp hι).mul
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (F.continuous_coe_combo n)))
  have hΘh : ∀ x ∈ univ \ (F.union ∩ G.union), Θ x = Circle.exp (2 * π * h x) := by
    intro x hx
    simp only [Θ, h, AddCircle.toCircle_apply_mk, div_one]
    split_ifs with hxA
    · have hxB : x ∉ G.union := fun h => hx.2 ⟨hxA, h⟩
      rw [e₂ _ (hoffB x hxB), ← Circle.coe_mul, ← Circle.exp_add, ← mul_add]
      rw [exp_eq_of_coe_eq (a := f₂ (ι x) + F.combo n x)
        (b := f₂ (ι x) + L x - G.combo m x) ?_]
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add, ← hL.1 x, AddCircle.coe_add]
      abel
    · rw [e₁ _ (hoffA x hxA), ← Circle.coe_mul, ← Circle.exp_add, ← mul_add]
  obtain ⟨g, hg, hgΘ⟩ := exists_lift_of_crossings hX hΘ
    (fun x => by rw [norm_mul, hθ1, one_mul]; exact Circle.norm_coe _) hh hΘh
  rw [continuousOn_univ] at hg
  have hF : HasCoefficient ι F θ (-n) := by
    refine ⟨⟨g, hg⟩, fun x => ?_⟩
    have h1 := hgΘ x (mem_univ x)
    simp only [Θ, AddCircle.toCircle_apply_mk, div_one] at h1
    show θ (ι x) = Circle.exp (2 * π * (g x + F.combo (-n) x))
    rw [show F.combo (-n) x = -F.combo n x by simp [CutFamily.combo,
      Finset.sum_neg_distrib], ← sub_eq_add_neg, mul_sub, Circle.exp_sub, Circle.coe_div, ← h1,
      mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
  refine ⟨hF, hF.of_coe_eq (-L) fun x => ?_⟩
  rw [AddCircle.coe_add, ContinuousMap.neg_apply, AddCircle.coe_neg, ← hL.1 x, AddCircle.coe_add,
    show F.combo (-n) x = -F.combo n x by simp [CutFamily.combo, Finset.sum_neg_distrib],
    AddCircle.coe_neg]
  abel

section Bound

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The pairing is linear in the coefficients.**  For one class and one family of cuts of the
surface one additive function of the coefficients of the dual maps is the pairing. -/
theorem exists_forall_chernPairing_eq (hι : LiftsFromSurface ι) (F : CutFamily X J)
    (o : Manifold.Orientation (𝓡 3) M) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ h : (J → ℤ) →+ ℝ, ∀ {d : ℕ} {H₁ H₂ : Set M} {α β : Fin d → Circle → M} {φ : M → ℤ}
      {k : ℤ} {v : J → ℤ}, HasChernPairing o H₁ H₂ α β φ s k →
        (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) → IsDual H₁ H₂ α β φ θ →
          HasCoefficient ι F θ v) → (k : ℝ) = h v := by
  classical
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  by_cases hex : ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      Manifold.VectorFieldClass.mk u hu = s ∧
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
  swap
  · refine ⟨0, fun hk _ => (hex ?_).elim⟩
    obtain ⟨e, he, u, hu, θ, ho, hs, hus, -⟩ := hk
    exact ⟨e, he, u, hu, ho, hs, hus⟩
  obtain ⟨e, he, u, hu, ho, rfl, hus⟩ := hex
  let D : (M → ℂ) → ℝ := fun θ => 2 * IsTuraevClass.degree o he θ u
  let Λ : AddSubgroup (J → ℤ) :=
    { carrier := {v | ∃ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧
        HasCoefficient ι F θ v}
      zero_mem' := ⟨fun _ => 1, contMDiff_const, fun _ => norm_one,
        ContinuousMap.const X 0, fun x => by simp⟩
      add_mem' := by
        rintro v v' ⟨θ, hθ, hθ1, hv⟩ ⟨θ', hθ', hθ'1, hv'⟩
        exact ⟨_, (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ'),
          fun x => by simp [hθ1, hθ'1], hv.mul hv'⟩
      neg_mem' := by
        rintro v ⟨θ, hθ, hθ1, hv⟩
        exact ⟨_, Complex.conjCLE.contDiff.comp_contMDiff hθ, fun x => by simp [hθ1], hv.conj⟩ }
  -- the value depends on the coefficients only
  have key : ∀ {θ θ' : M → ℂ} {v : J → ℤ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ' → (∀ x, ‖θ x‖ = 1) → (∀ x, ‖θ' x‖ = 1) →
      HasCoefficient ι F θ v → HasCoefficient ι F θ' v → D θ = D θ' := by
    intro θ θ' v hθ hθ' hθ1 hθ'1 hv hv'
    obtain ⟨g, hg⟩ := hv
    obtain ⟨g', hg'⟩ := hv'
    have hne : ∀ x, θ' x ≠ 0 := fun x h => by simpa [h] using hθ'1 x
    obtain ⟨f, hf, hfθ⟩ := hι (fun x => θ x / θ' x) (hθ.continuous.div₀ hθ'.continuous hne)
      (fun x => by simp [hθ1, hθ'1]) ⟨g - g', fun x => by
        rw [hg, hg', ← Circle.coe_div, ← Circle.exp_sub, ContinuousMap.sub_apply]
        congr 2
        ring⟩
    show 2 * IsTuraevClass.degree o he θ u = 2 * IsTuraevClass.degree o he θ' u
    rw [degree_eq_of_lift o he ho hθ hθ' hθ'1 hf
      (fun x => by rw [← hfθ x, mul_div_cancel₀ _ (hne x)]) hus hu.2.1]
  let T : Λ →+ ℝ := AddMonoidHom.mk' (fun v => D v.2.choose) fun v v' => by
    obtain ⟨hθ, hθ1, hv⟩ := v.2.choose_spec
    obtain ⟨hθ', hθ'1, hv'⟩ := v'.2.choose_spec
    obtain ⟨hη, hη1, hw⟩ := (v + v').2.choose_spec
    have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => v.2.choose x * v'.2.choose x :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hθ.prodMk_space hθ')
    rw [key hη hm hη1 (fun x => by simp [hθ1, hθ'1]) hw (hv.mul hv')]
    simp only [D]
    rw [degree_mul he ho hθ hθ' hθ1 hθ'1 hus hu.2.1, mul_add]
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible ℝ)
    Λ.subtype Subtype.val_injective T
  refine ⟨h, fun {d H₁ H₂ α β φ k v} hk hc => ?_⟩
  obtain ⟨e', he', u', hu', θ, ho', hs', hus', hθ, hθ1, hd, hk⟩ := hk
  have hv := hc θ hθ.continuous hθ1 hd
  have e1 : IsTuraevClass.degree o he θ u = IsTuraevClass.degree o he' θ u' :=
    (integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hθ hθ1 hus hu.2.1 hus' hu'.2.1
      (Quotient.exact hs'.symm)).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' hθ hθ1 hus' hu'.2.1)
  have hmem : v ∈ Λ := ⟨θ, hθ, hθ1, hv⟩
  have hTv : h v = k := by
    have h1 : h v = T ⟨v, hmem⟩ := DFunLike.congr_fun hh ⟨v, hmem⟩
    obtain ⟨hη, hη1, hw⟩ := (⟨v, hmem⟩ : Λ).2.choose_spec
    rw [h1, hk, ← e1]
    exact key hη hθ hη1 hθ1 hw hv
  exact hTv.symm

/-- **The bound.**  For one class and one family of cuts of the surface the pairing is at most a
constant times the sum of the absolute values of the coefficients of the dual maps. -/
theorem exists_forall_abs_chernPairing_le (hι : LiftsFromSurface ι) (F : CutFamily X J)
    (o : Manifold.Orientation (𝓡 3) M) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∃ C : ℕ, ∀ {d : ℕ} {H₁ H₂ : Set M} {α β : Fin d → Circle → M} {φ : M → ℤ} {k : ℤ}
      {v : J → ℤ}, HasChernPairing o H₁ H₂ α β φ s k →
        (∀ θ, Continuous θ → (∀ x, ‖θ x‖ = 1) → IsDual H₁ H₂ α β φ θ →
          HasCoefficient ι F θ v) →
        |(k : ℝ)| ≤ C * ∑ i, |(v i : ℝ)| := by
  classical
  obtain ⟨h, hh⟩ := exists_forall_chernPairing_eq hι F o s
  refine ⟨⌈∑ i, |h (Pi.single i 1)|⌉₊, fun {d H₁ H₂ α β φ k v} hk hc => ?_⟩
  have hsum : h v = ∑ i, (v i : ℝ) * h (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hh hk hc, hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.le_ceil _)) (abs_nonneg _)
  exact Finset.single_le_sum (f := fun i => |h (Pi.single i 1)|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)

end Bound

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinAdmissible
