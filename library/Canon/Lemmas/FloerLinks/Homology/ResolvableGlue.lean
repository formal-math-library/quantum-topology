/-
Resolvable objects from resolutions by resolvable objects.
-/
import Canon.Lemmas.FloerLinks.Homology.BoundedResolution
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Gluing resolvable objects

An object resolvable at `m` is resolvable at every lower bound. An object that has a resolution
by resolvable objects, the bounds growing by the slope from each step to the next, is resolvable;
in particular so is the cokernel of a map of resolvable objects that is injective.

## Main results

* `FloerLinks.IsResolvable.anti`: lowering the bound.
* `FloerLinks.isResolvable_of_covers`: resolutions by resolvable objects.
* `FloerLinks.isResolvable_of_epi`: quotients by resolvable kernels.
-/

universe v u

open CategoryTheory Limits ZeroObject

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A] {Low : ℤ → ObjectProperty A} {D : ℤ}

/-- A resolvable object is resolvable at every lower bound. -/
theorem IsResolvable.anti (hanti : ∀ n n' (X : A), n' ≤ n → Low n X → Low n' X) {m m' : ℤ}
    {X : A} (h : IsResolvable Low D m X) (hm : m' ≤ m) : IsResolvable Low D m' X := by
  obtain ⟨S, hX, hS⟩ := h
  refine ⟨fun n Y => ∃ n', n ≤ n' ∧ S n' Y, ⟨m, hm, hX⟩, ?_⟩
  rintro n Y ⟨n', hn, hY⟩
  obtain ⟨P, π, h1, h2, h3, h4⟩ := hS n' Y hY
  exact ⟨P, π, h1, hanti n' n P hn h2, h3, n' + D, by omega, h4⟩

/-- When `f` and `g` are jointly monic and `ker f` maps onto `ker π` by `g`, an epimorphism `p`
gives a short exact sequence `ker p → ker (p ≫ f) → ker π`. -/
theorem shortExact_kernel_comp {P Z Y W : A} (p : P ⟶ Z) [Epi p] (f : Z ⟶ W) (g : Z ⟶ Y)
    {V : A} (π : Y ⟶ V) (a : kernel p ⟶ kernel (p ≫ f)) (ha : a ≫ kernel.ι (p ≫ f) = kernel.ι p)
    (b : kernel (p ≫ f) ⟶ kernel π) (hb : b ≫ kernel.ι π = kernel.ι (p ≫ f) ≫ p ≫ g)
    (hmono : ∀ (T : A) (z : T ⟶ Z), z ≫ f = 0 → z ≫ g = 0 → z = 0)
    (hlift : ∀ (T : A) (y : T ⟶ Y), y ≫ π = 0 → ∃ z : T ⟶ Z, z ≫ f = 0 ∧ z ≫ g = y) :
    ∃ w : a ≫ b = 0, (ShortComplex.mk a b w).ShortExact := by
  have hab : a ≫ b = 0 := by
    rw [← cancel_mono (kernel.ι π), zero_comp, Category.assoc, hb, reassoc_of% ha,
      kernel.condition_assoc, zero_comp]
  refine ⟨hab, { exact := ?_, mono_f := ?_, epi_g := ?_ }⟩
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x (hx : x ≫ b = 0)
    have hg : (x ≫ kernel.ι (p ≫ f) ≫ p) ≫ g = 0 := by
      have h := hx =≫ kernel.ι π
      rw [zero_comp, Category.assoc, hb] at h
      simpa only [Category.assoc] using h
    have hf : (x ≫ kernel.ι (p ≫ f) ≫ p) ≫ f = 0 := by
      simp only [Category.assoc, kernel.condition, comp_zero]
    refine ⟨T, 𝟙 _, inferInstance, kernel.lift p (x ≫ kernel.ι (p ≫ f)) ?_, ?_⟩
    · rw [Category.assoc]
      exact hmono _ _ hf hg
    · rw [← cancel_mono (kernel.ι (p ≫ f))]
      simp [ha]
  · have : Mono (a ≫ kernel.ι (p ≫ f)) := by
      rw [ha]
      infer_instance
    exact mono_of_mono a (kernel.ι (p ≫ f))
  · show Epi b
    rw [epi_iff_surjective_up_to_refinements]
    intro T y
    obtain ⟨z, hzf, hzg⟩ := hlift T (y ≫ kernel.ι π) (by simp)
    obtain ⟨T', τ, _, x, hx⟩ := surjective_up_to_refinements_of_epi p z
    refine ⟨T', τ, inferInstance, kernel.lift (p ≫ f) x ?_, ?_⟩
    · rw [← Category.assoc, ← hx, Category.assoc, hzf, comp_zero]
    · rw [← cancel_mono (kernel.ι π)]
      simp only [Category.assoc, hb, kernel.lift_ι_assoc]
      rw [← Category.assoc x p g, ← hx, Category.assoc, hzg]

/-- An object with a resolution by resolvable objects is resolvable. -/
theorem isResolvable_of_covers (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    (hzero : ∀ n (X : A), IsZero X → Low n X) (S : ℤ → ObjectProperty A)
    (hS : ∀ n Z, S n Z → ∃ (Y : A) (π : Y ⟶ Z),
      IsResolvable Low D n Y ∧ Epi π ∧ S (n + D) (kernel π))
    {m : ℤ} {X : A} (hX : S m X) : IsResolvable Low D m X := by
  refine ⟨fun n Z => ∃ U : ShortComplex A, U.ShortExact ∧ U.X₂ = Z ∧
    IsResolvable Low D n U.X₁ ∧ S n U.X₃,
    ⟨ShortComplex.mk (0 : (0 : A) ⟶ X) (𝟙 X) zero_comp,
      { exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance }, rfl,
      isResolvable_of_isZero hzero m (isZero_zero A), hX⟩, ?_⟩
  rintro n _ ⟨U, hU, rfl, hU₁, hU₃⟩
  have := hU.mono_f
  have := hU.epi_g
  obtain ⟨Y, π, hY, _, hK⟩ := hS n _ hU₃
  let ι : U.X₁ ⟶ pullback U.g π := pullback.lift U.f 0 (by simp)
  have hι : ι ≫ pullback.fst U.g π = U.f := pullback.lift_fst _ _ _
  have hT : (ShortComplex.mk ι (pullback.snd U.g π) (pullback.lift_snd _ _ _)).ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro T x (hx : x ≫ pullback.snd U.g π = 0)
      have h0 : (x ≫ pullback.fst U.g π) ≫ U.g = 0 := by
        rw [Category.assoc, pullback.condition, reassoc_of% hx, zero_comp]
      refine ⟨T, 𝟙 _, inferInstance, hU.exact.lift _ h0, ?_⟩
      refine pullback.hom_ext ?_ ?_
      · simp [hι]
      · show (𝟙 T ≫ x) ≫ pullback.snd U.g π = (hU.exact.lift _ h0 ≫ ι) ≫ pullback.snd U.g π
        rw [Category.id_comp, hx, Category.assoc (hU.exact.lift _ h0),
          show ι ≫ pullback.snd U.g π = 0 from pullback.lift_snd _ _ _, comp_zero]
    · have : Mono (ι ≫ pullback.fst U.g π) := by rw [hι]; infer_instance
      exact mono_of_mono ι (pullback.fst U.g π)
    · show Epi (pullback.snd U.g π)
      infer_instance
  obtain ⟨P, p, hP, hlow, _, hKp⟩ := (isResolvable_of_shortExact hsum hT hU₁ hY).exists_cover
  obtain ⟨w, hw⟩ := shortExact_kernel_comp p (pullback.fst U.g π) (pullback.snd U.g π) π
    (kernel.lift _ (kernel.ι p) (by simp)) (kernel.lift_ι _ _ _)
    (kernel.lift π (kernel.ι (p ≫ pullback.fst U.g π) ≫ p ≫ pullback.snd U.g π) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc p,
        kernel.condition_assoc]
      exact zero_comp))
    (kernel.lift_ι _ _ _)
    (fun T z hf hg => pullback.hom_ext (by rw [hf, zero_comp]) (by rw [hg, zero_comp]))
    fun T y hy => ⟨pullback.lift 0 y (by simp [hy]), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  exact ⟨P, p ≫ pullback.fst U.g π, hP, hlow, epi_comp _ _, _, hw, rfl, hKp, hK⟩

/-- A quotient of a resolvable object by a kernel resolvable one step further is resolvable. -/
theorem isResolvable_of_epi (hsum : ∀ n (X Y : A), Low n X → Low n Y → Low n (X ⊞ Y))
    (hzero : ∀ n (X : A), IsZero X → Low n X) {m : ℤ} {X Y : A} (π : Y ⟶ X) [Epi π]
    (hY : IsResolvable Low D m Y) (hK : IsResolvable Low D (m + D) (kernel π)) :
    IsResolvable Low D m X := by
  refine isResolvable_of_covers hsum hzero (fun n Z => IsResolvable Low D n Z ∨
    ∃ (Y : A) (π : Y ⟶ Z), Epi π ∧ IsResolvable Low D n Y ∧ IsResolvable Low D (n + D) (kernel π))
    ?_ (Or.inr ⟨Y, π, ‹_›, hY, hK⟩)
  rintro n Z (hZ | ⟨Y, π, hπ, hY, hK⟩)
  · exact ⟨Z, 𝟙 Z, hZ, inferInstance,
      Or.inl (isResolvable_of_isZero hzero _ (isZero_kernel_of_mono (𝟙 Z)))⟩
  · exact ⟨Y, π, hY, hπ, Or.inl hK⟩

end FloerLinks
