/-
Complexes whose homology is the group of Laurent polynomials.
-/
import Canon.HeegaardFloer.PlusHomology

/-!
# Complexes with the homology of Laurent polynomials

When the homology of a part of a complex is `ℤ[U, U⁻¹]`, every cycle of the part has a Laurent
polynomial as its class.  If a group acts on the basis and its generators act by powers of `U`, then
all of the group does.

## Main results

* `HeegaardFloer.HasLaurentHomology.exists_value`: the classes of the cycles.
* `HeegaardFloer.hasLaurentHomology_zero`: the case without differential.
* `HeegaardFloer.value_eq_of_closure_eq_top`: the action of the group.
-/

noncomputable section

namespace HeegaardFloer

/-- The Laurent polynomials as classes of the cycles of a complex on the basis `V` itself. -/
theorem HasLaurentHomology.exists_value {B : Type*} {δ : Module.End ℤ (B →₀ ℤ)} {V : Set B}
    {R : (B → B) → ℤ → Prop} (h : HasLaurentHomology δ V R) {δ' : Module.End ℤ (V →₀ ℤ)}
    (hδ : ∀ x, Finsupp.lmapDomain ℤ ℤ Subtype.val (δ' x) =
      δ (Finsupp.lmapDomain ℤ ℤ Subtype.val x)) :
    ∃ e : LinearMap.ker δ' →ₗ[ℤ] (ℤ →₀ ℤ), Function.Surjective e ∧
      (∀ x, e x = 0 ↔ (x : V →₀ ℤ) ∈ LinearMap.range δ') ∧
      ∀ (t : B → B) (k : ℤ), R t k → ∀ f : V → V, (∀ v, (f v : B) = t v) →
        ∀ x y : LinearMap.ker δ', (y : V →₀ ℤ) = Finsupp.mapDomain f (x : V →₀ ℤ) →
          e y = Finsupp.mapDomain (· + k) (e x) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have hinj : Function.Injective (Finsupp.lmapDomain ℤ ℤ (Subtype.val : V → B)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  have hsup (x : V →₀ ℤ) : Finsupp.lmapDomain ℤ ℤ Subtype.val x ∈ Finsupp.supported ℤ ℤ V := by
    classical
    refine (Finsupp.mem_supported _ _).2 fun b hb => ?_
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
    exact v.2
  have hsurj (u : B →₀ ℤ) (hu : u ∈ Finsupp.supported ℤ ℤ V) :
      ∃ x : V →₀ ℤ, Finsupp.lmapDomain ℤ ℤ Subtype.val x = u :=
    ⟨u.comapDomain Subtype.val Subtype.val_injective.injOn,
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _
        (by rw [Subtype.range_coe]; exact (Finsupp.mem_supported _ _).1 hu)⟩
  have hker (x : LinearMap.ker δ') : Finsupp.lmapDomain ℤ ℤ Subtype.val (x : V →₀ ℤ) ∈
      LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V :=
    ⟨LinearMap.mem_ker.2 (by rw [← hδ, LinearMap.mem_ker.1 x.2, map_zero]), hsup _⟩
  let ι : LinearMap.ker δ' →ₗ[ℤ] ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) :=
    (Finsupp.lmapDomain ℤ ℤ Subtype.val ∘ₗ (LinearMap.ker δ').subtype).codRestrict _ hker
  refine ⟨e ∘ₗ ι, fun p => ?_, fun x => (h2 _).trans ?_, fun t k ht f hf x y hxy => ?_⟩
  · obtain ⟨⟨u, hu, hu'⟩, rfl⟩ := h1 p
    obtain ⟨x, rfl⟩ := hsurj u hu'
    exact ⟨⟨x, hinj (by rw [hδ, map_zero]; exact hu)⟩, rfl⟩
  · constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨y, rfl⟩ := hsurj u hu
      exact ⟨y, hinj (by rw [hδ]; exact hux)⟩
    · rintro ⟨y, hy⟩
      exact ⟨_, hsup y, by rw [← hδ, hy]; rfl⟩
  · refine h3 t k ht (ι x) (ι y) ?_
    change Finsupp.mapDomain _ (y : V →₀ ℤ) = Finsupp.mapDomain _ (Finsupp.mapDomain _ (x : V →₀ ℤ))
    rw [hxy, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · (x : V →₀ ℤ)) (funext hf)

/-- Without differential, a basis numbered by the integers has the homology of Laurent
polynomials. -/
theorem hasLaurentHomology_zero {B : Type*} {V : Set B} {R : (B → B) → ℤ → Prop} {f : B → ℤ}
    (hf : Set.BijOn f V Set.univ) (hR : ∀ t k, R t k → ∀ v ∈ V, f (t v) = f v + k) :
    HasLaurentHomology (0 : Module.End ℤ (B →₀ ℤ)) V R := by
  choose g hg hfg using fun m => hf.surjOn (Set.mem_univ m)
  refine ⟨Finsupp.lmapDomain ℤ ℤ f ∘ₗ Submodule.subtype _, fun p => ?_, fun v => ?_,
    fun t k ht v w h => ?_⟩
  · classical
    refine ⟨⟨Finsupp.mapDomain g p, LinearMap.mem_ker.2 rfl, (Finsupp.mem_supported _ _).2
      fun b hb => ?_⟩, ?_⟩
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
      exact hg m
    · change Finsupp.mapDomain f (Finsupp.mapDomain g p) = p
      rw [← Finsupp.mapDomain_comp, show f ∘ g = id from funext hfg, Finsupp.mapDomain_id]
  · rw [Submodule.map_zero, Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Finsupp.mapDomain_injOn V hf.injOn ((Finsupp.mem_supported _ _).1 v.2.2) (by simp)
        (h.trans Finsupp.mapDomain_zero.symm)
    · exact (congrArg (Finsupp.mapDomain f) h).trans Finsupp.mapDomain_zero
  · change Finsupp.mapDomain f (w : B →₀ ℤ) = Finsupp.mapDomain _ (Finsupp.mapDomain f (v : B →₀ ℤ))
    rw [h, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun b hb => hR t k ht b ((Finsupp.mem_supported _ _).1 v.2.2 hb)

/-- If the generators of a group act by powers of `U`, then so do all its elements. -/
theorem value_eq_of_closure_eq_top {V A : Type*} [AddGroup A] {δ : Module.End ℤ (V →₀ ℤ)}
    {f : A → V → V} (h0 : f 0 = id) (hadd : ∀ a a', f (a + a') = f a ∘ f a')
    (hδ : ∀ a x, δ (Finsupp.mapDomain (f a) x) = Finsupp.mapDomain (f a) (δ x))
    {e : LinearMap.ker δ → (ℤ →₀ ℤ)} {k : A →+ ℤ} {s : Set A} (hs : AddSubgroup.closure s = ⊤)
    (h : ∀ a ∈ s, ∀ x y : LinearMap.ker δ, (y : V →₀ ℤ) = Finsupp.mapDomain (f a) x →
      e y = Finsupp.mapDomain (· + k a) (e x)) (a : A) (x y : LinearMap.ker δ)
    (hxy : (y : V →₀ ℤ) = Finsupp.mapDomain (f a) x) : e y = Finsupp.mapDomain (· + k a) (e x) := by
  induction (hs ▸ AddSubgroup.mem_top a : a ∈ AddSubgroup.closure s) using
    AddSubgroup.closure_induction generalizing x y with
  | mem a ha => exact h a ha x y hxy
  | zero =>
    obtain rfl : y = x := Subtype.ext (by rw [hxy, h0, Finsupp.mapDomain_id])
    simp only [map_zero, add_zero]
    exact Finsupp.mapDomain_id.symm
  | add a a' _ _ ha ha' =>
    have hx : Finsupp.mapDomain (f a') (x : V →₀ ℤ) ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker, hδ, LinearMap.mem_ker.1 x.2, Finsupp.mapDomain_zero]
    rw [ha ⟨_, hx⟩ y (by rw [hxy, hadd, Finsupp.mapDomain_comp]), ha' x ⟨_, hx⟩ rfl,
      ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · (e x)) (funext fun m => by
      simp only [Function.comp_apply, map_add]
      ring)
  | neg a _ ha =>
    have h1 := ha y x (by
      rw [hxy, ← Finsupp.mapDomain_comp, ← hadd, add_neg_cancel, h0, Finsupp.mapDomain_id])
    rw [h1, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_id.symm.trans
      (congrArg (Finsupp.mapDomain · (e y)) (funext fun m => ?_))
    simp

end HeegaardFloer

end
