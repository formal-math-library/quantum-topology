/-
Horizontal functions on connected smooth schemes are constant.
-/
import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Mathlib.RingTheory.Filtration

/-!
# Horizontal functions are constant

Over an algebraically closed field of characteristic zero a function on a connected smooth scheme
which is killed by all vector fields is a constant.  Near a rational point at which it vanishes
it lies in every power of the maximal ideal, by Euler's identity in local coordinates, so it
vanishes on a neighbourhood by Krull's intersection theorem.

## Main results

* `LanglandsSatake.exists_eq_algebraMap_of_mem_horizontalFunctions`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TopologicalSpace

namespace LanglandsSatake

open DerivedGeometry ClassicalLanglands AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

section Coordinates

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n)) (φ : A →ₐ[k] k)

/-- The Euler derivation of the coordinates centred at a rational point. -/
def eulerAt : Derivation k A A :=
  ∑ l, (c.coord l - algebraMap k A (φ (c.coord l))) • c.deriv l

/-- An element less its value at a rational point lies in the ideal of the point. -/
theorem sub_algebraMap_mem_ker (a : A) : a - algebraMap k A (φ a) ∈ RingHom.ker φ := by
  simp [RingHom.mem_ker]

/-- The value of the Euler derivation at an element. -/
theorem eulerAt_apply (a : A) :
    eulerAt c φ a = ∑ l, (c.coord l - algebraMap k A (φ (c.coord l))) * c.deriv l a := by
  rw [eulerAt, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- The Euler derivation takes its values in the ideal of the point. -/
theorem eulerAt_mem_ker (a : A) : eulerAt c φ a ∈ RingHom.ker φ := by
  rw [eulerAt_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (sub_algebraMap_mem_ker φ _)

/-- The centred Euler derivation is the identity modulo the square of the ideal of the point. -/
theorem eulerAt_sub_mem_sq {a : A} (ha : a ∈ RingHom.ker φ) :
    eulerAt c φ a - a ∈ RingHom.ker φ ^ 2 := by
  classical
  set I : Ideal A := RingHom.ker φ
  let D : Derivation k A (A ⧸ (I ^ 2)) := Derivation.mk'
    ((Ideal.Quotient.mkₐ k (I ^ 2)).toLinearMap ∘ₗ
      (LinearMap.id - (Algebra.linearMap k A) ∘ₗ φ.toLinearMap))
    fun x y => by
      have hxy : (x - algebraMap k A (φ x)) * (y - algebraMap k A (φ y)) ∈ I ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (sub_algebraMap_mem_ker φ x) (sub_algebraMap_mem_ker φ y)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Algebra.linearMap_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_add]
      refine Ideal.Quotient.eq.2 ?_
      rw [map_mul, map_mul]
      convert (I ^ 2).neg_mem hxy using 1
      ring
  have hD : D = (Algebra.linearMap A (A ⧸ I ^ 2)).compDer (eulerAt c φ) :=
    c.derivation_ext fun j => by
      change Ideal.Quotient.mk (I ^ 2) (c.coord j - algebraMap k A (φ (c.coord j))) =
        Ideal.Quotient.mk (I ^ 2) (eulerAt c φ (c.coord j))
      congr 1
      rw [eulerAt_apply, Finset.sum_eq_single j] <;> simp +contextual
  have h := Derivation.congr_fun hD a
  change Ideal.Quotient.mk (I ^ 2) (a - algebraMap k A (φ a)) =
    Ideal.Quotient.mk (I ^ 2) (eulerAt c φ a) at h
  rw [show φ a = 0 from ha, map_zero, sub_zero] at h
  exact Ideal.Quotient.eq.1 h.symm

/-- On the `N`th power of the ideal of the point the Euler derivation is multiplication by `N`
modulo the next power. -/
theorem eulerAt_sub_nsmul_mem (N : ℕ) {a : A} (ha : a ∈ RingHom.ker φ ^ N) :
    eulerAt c φ a - N • a ∈ RingHom.ker φ ^ (N + 1) := by
  induction N generalizing a with
  | zero => simpa using eulerAt_mem_ker c φ a
  | succ N ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb m hm => ?_) fun x y hx hy => ?_
    · have h₁ : (eulerAt c φ b - N • b) * m ∈ RingHom.ker φ ^ (N + 1 + 1) := by
        rw [pow_succ _ (N + 1)]
        exact Ideal.mul_mem_mul (ih hb) hm
      have h₂ : b * (eulerAt c φ m - m) ∈ RingHom.ker φ ^ (N + 1 + 1) := by
        rw [show N + 1 + 1 = N + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul hb (eulerAt_sub_mem_sq c φ hm)
      convert add_mem h₁ h₂ using 1
      simp only [Derivation.leibniz, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    · convert add_mem hx hy using 1
      rw [map_add, smul_add]
      abel

/-- In characteristic zero an element with vanishing derivatives that vanishes at a rational
point lies in every power of the ideal of the point. -/
theorem mem_pow_ker_of_deriv_eq_zero [CharZero k] {g : A} (hg : ∀ l, c.deriv l g = 0)
    (h0 : φ g = 0) (N : ℕ) : g ∈ RingHom.ker φ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using (h0 : g ∈ RingHom.ker φ)
    have h := eulerAt_sub_nsmul_mem c φ N ih
    rw [eulerAt_apply, Finset.sum_eq_zero (fun l _ => by rw [hg, mul_zero]), zero_sub,
      neg_mem_iff, nsmul_eq_mul] at h
    have h' := (RingHom.ker φ ^ (N + 1)).mul_mem_left (algebraMap k A (N : k)⁻¹) h
    rwa [← mul_assoc, ← map_natCast (algebraMap k A), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), map_one, one_mul] at h'

/-- An element with vanishing derivatives that vanishes at a rational point is killed by an
element that does not vanish there. -/
theorem exists_mul_eq_zero_of_deriv_eq_zero [CharZero k] [IsNoetherianRing A] {g : A}
    (hg : ∀ l, c.deriv l g = 0) (h0 : φ g = 0) : ∃ a, φ a ≠ 0 ∧ a * g = 0 := by
  have hmem : g ∈ (⨅ N : ℕ, RingHom.ker φ ^ N • ⊤ : Submodule A A) := by
    rw [Submodule.mem_iInf]
    intro N
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact mem_pow_ker_of_deriv_eq_zero c φ hg h0 N
  obtain ⟨⟨r, hr⟩, hrg⟩ := ((RingHom.ker φ).mem_iInf_smul_pow_eq_bot_iff g).1 hmem
  refine ⟨1 - r, ?_, ?_⟩
  · rw [map_sub, map_one, show φ r = 0 from hr, sub_zero]
    exact one_ne_zero
  · rw [sub_mul, one_mul, ← smul_eq_mul, hrg, sub_self]

end Coordinates

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The value of a function at a rational point. -/
def evalAtPoint (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) : Γ(X.left, ⊤) →ₐ[k] k where
  __ := (z.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
  commutes' c := by
    have h : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫ z.left.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of k)).hom = 𝟙 _ := by
      rw [← Category.assoc X.hom.appTop, ← Scheme.Hom.comp_appTop, Over.w z]
      simp
    refine Eq.trans ?_ (congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k => φ.hom c) h)
    have hX : X.hom.appLE ⊤ ⊤ (le_top.trans_eq X.hom.preimage_top.symm) = X.hom.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    change (z.left.appTop ≫ _).hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ ⊤ _).hom c) = _
    rw [hX]
    rfl

/-- The value at a rational point of a function defined near it. -/
def evalNear (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {U : X.left.Opens}
    (h : ⊤ ≤ z.left ⁻¹ᵁ U) : Γ(X.left, U) →ₐ[k] k where
  __ := (z.left.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
  commutes' c := by
    have h1 : X.hom.appLE ⊤ U (le_top.trans_eq X.hom.preimage_top.symm) ≫ z.left.appLE U ⊤ h =
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom.appLE ⊤ ⊤ (by simp) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [Over.w z]
    change (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ((z.left.appLE U ⊤ h).hom
      ((X.hom.appLE ⊤ U _).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = _
    have h2 : (z.left.appLE U ⊤ h).hom
        ((X.hom.appLE ⊤ U (le_top.trans_eq X.hom.preimage_top.symm)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c := by
      refine (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) h1).trans ?_
      simp [Scheme.Hom.appLE]
      exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
        ((Spec (CommRingCat.of k)).presheaf.map_id (Opposite.op ⊤))
    rw [h2]
    simp

/-- The value at a point of the restriction of a global function. -/
theorem evalNear_restrictSections (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {U : X.left.Opens} (h : ⊤ ≤ z.left ⁻¹ᵁ U) (f : Γ(X.left, ⊤)) :
    evalNear z h (restrictSections X (le_top : U ≤ ⊤) f) = evalAtPoint z f := by
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ((z.left.appLE U ⊤ h).hom
    ((X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom f)) = _
  refine congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom ?_
  refine (congrArg (fun φ => φ.hom f) (Scheme.Hom.map_appLE z.left h _)).trans ?_
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- A function is invertible at a rational point exactly when its value there is not zero. -/
theorem ratPointImage_mem_basicOpen_iff (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {U : X.left.Opens} (h : ⊤ ≤ z.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    ratPointImage z ∈ X.left.basicOpen a ↔ evalNear z h a ≠ 0 := by
  have hb : z.left ⁻¹ᵁ X.left.basicOpen a =
      (Spec (CommRingCat.of k)).basicOpen (z.left.appLE U ⊤ h a) := by
    rw [Scheme.preimage_basicOpen, Scheme.Hom.appLE]
    exact (((Spec (CommRingCat.of k)).basicOpen_res _ _).trans (top_inf_eq _)).symm
  have hk : ∀ b : Γ(Spec (CommRingCat.of k), ⊤), IsLocalRing.closedPoint k ∈
      (Spec (CommRingCat.of k)).basicOpen b ↔ (Scheme.ΓSpecIso (CommRingCat.of k)).hom b ≠ 0 := by
    intro b
    refine (iff_of_eq (congrArg (IsLocalRing.closedPoint k ∈ ·) (basicOpen_eq_of_affine' b))).trans ?_
    change _ ∉ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  refine Iff.trans ?_ (hk (z.left.appLE U ⊤ h a))
  rw [← hb]
  rfl

variable [IsAlgClosed k] [CharZero k] [Smooth X.hom]

omit [IsAlgClosed k] in
/-- A horizontal function that vanishes at a rational point vanishes near it. -/
theorem exists_restrictSections_eq_zero {f : Γ(X.left, ⊤)} (hf : f ∈ horizontalFunctions X)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (h0 : evalAtPoint z f = 0) :
    ∃ V : X.left.Opens, ratPointImage z ∈ V ∧ restrictSections X (le_top : V ≤ ⊤) f = 0 := by
  obtain ⟨U, hzU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (ratPointImage z)
  have h : ⊤ ≤ z.left ⁻¹ᵁ U := fun w _ => by
    change z.left w ∈ U
    have : Subsingleton (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
    rwa [Subsingleton.elim w (IsLocalRing.closedPoint k)]
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, U) :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hd : ∀ l, c.deriv l (restrictSections X (le_top : U ≤ ⊤) f) = 0 := fun l => by
    simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker] at hf
    have h1 := hf U (coordinateField hU c le_rfl l)
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
    have h2 := vectorFieldApply_coordinateField hU c le_rfl l
      (restrictSections X (le_top : U ≤ ⊤) f)
    rw [restrictSections_self, restrictSections_self] at h2
    exact h2.symm.trans h1
  obtain ⟨a, ha, hag⟩ := exists_mul_eq_zero_of_deriv_eq_zero c (evalNear z h) hd
    ((evalNear_restrictSections z h f).trans h0)
  refine ⟨X.left.basicOpen a, (ratPointImage_mem_basicOpen_iff z h a).2 ha, ?_⟩
  have h3 := congrArg (restrictSections X (X.left.basicOpen_le a)) hag
  rw [map_mul, map_zero, restrictSections_restrictSections] at h3
  exact ((RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace a).mul_right_eq_zero).1 h3

/-- **Horizontal functions are constant** on a connected smooth scheme over an algebraically
closed field of characteristic zero. -/
theorem exists_eq_algebraMap_of_mem_horizontalFunctions [ConnectedSpace X.left]
    {f : Γ(X.left, ⊤)} (hf : f ∈ horizontalFunctions X) : ∃ c : k, f = algebraMap k _ c := by
  obtain ⟨z, -⟩ := exists_ratPoint_mem (X := X) isClosed_univ Set.univ_nonempty
  refine ⟨evalAtPoint z f, ?_⟩
  set g := f - algebraMap k Γ(X.left, ⊤) (evalAtPoint z f)
  have hg : g ∈ horizontalFunctions X := by
    refine sub_mem hf ?_
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ ?_
    simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker]
    intro U θ
    change vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) 1) = 0
    rw [map_one]
    have h := vectorFieldApply_mul θ (1 : Γ(X.left, U)) 1
    rwa [one_mul, one_mul, left_eq_add] at h
  have hgz : evalAtPoint z g = 0 := by simp [g]
  let W : X.left.Opens :=
    ⨆ V : {V : X.left.Opens // restrictSections X (le_top : V ≤ ⊤) g = 0}, V.1
  let D : X.left.Opens := X.left.basicOpen g
  have hdisj : ∀ x, x ∈ W → x ∉ D := by
    intro x hx hxD
    obtain ⟨⟨V, hV⟩, hxV⟩ := Opens.mem_iSup.1 hx
    rw [Scheme.mem_basicOpen X.left g x (Opens.mem_top x)] at hxD
    have h1 := TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (le_top : V ≤ ⊤)) x hxV g
    change X.left.presheaf.germ V x hxV (restrictSections X (le_top : V ≤ ⊤) g) = _ at h1
    rw [hV, map_zero] at h1
    rw [← h1] at hxD
    exact not_isUnit_zero hxD
  have htop : ∀ x : X.left, x ∈ W ∨ x ∈ D := by
    by_contra hne
    push Not at hne
    obtain ⟨y, hyW, hyD⟩ := hne
    obtain ⟨w, hw⟩ := exists_ratPoint_mem (X := X)
      (W.isOpen.union D.isOpen).isClosed_compl
      ⟨y, fun h => h.elim hyW hyD⟩
    refine hw ?_
    by_cases h0 : evalAtPoint w g = 0
    · obtain ⟨V, hwV, hV⟩ := exists_restrictSections_eq_zero hg w h0
      exact Or.inl (Opens.mem_iSup.2 ⟨⟨V, hV⟩, hwV⟩)
    · have htop : ⊤ ≤ w.left ⁻¹ᵁ (⊤ : X.left.Opens) := le_of_eq w.left.preimage_top.symm
      refine Or.inr ((ratPointImage_mem_basicOpen_iff w htop g).2 fun h1 => h0 ?_)
      refine (evalNear_restrictSections w htop g).symm.trans ?_
      rw [restrictSections_self]
      exact h1
  have hclopen : IsClopen (W : Set X.left) := by
    refine ⟨isOpen_compl_iff.1 ?_, W.isOpen⟩
    convert D.isOpen using 1
    ext x
    exact ⟨fun h => (htop x).resolve_left h, fun h h' => hdisj x h' h⟩
  have hWtop : W = ⊤ := by
    obtain ⟨V, hzV, hV⟩ := exists_restrictSections_eq_zero hg z hgz
    exact Opens.ext (hclopen.eq_univ ⟨_, Opens.mem_iSup.2 ⟨⟨V, hV⟩, hzV⟩⟩)
  have hg0 : g = 0 := by
    refine X.left.sheaf.eq_of_locally_eq'
      (fun V : {V : X.left.Opens // restrictSections X (le_top : V ≤ ⊤) g = 0} => V.1) ⊤
      (fun V => homOfLE le_top) hWtop.ge g 0 fun V => ?_
    rw [map_zero]
    exact V.2
  exact sub_eq_zero.1 hg0

end LanglandsSatake

end
