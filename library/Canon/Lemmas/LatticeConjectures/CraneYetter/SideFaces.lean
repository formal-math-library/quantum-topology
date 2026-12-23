/-
The sum over the index of a vertical tetrahedron is the sum over junctions.
-/
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.TheorySymbol
import Canon.Lemmas.LatticeConjectures.Modular.Kill
import Canon.Lemmas.LatticeConjectures.Modular.Mirror
import Canon.Lemmas.LatticeConjectures.Modular.RingKill

/-!
# Side faces: vertical indices as junctions

A vertical tetrahedron of the prism carries an index of the split basis at one of its two
four-simplices and the dual vector of that index at the other. The quantum trace of a coupon
against the adjoint of another is an inner product of coupons, in which the split basis and the
bent junctions are both orthogonal and complete, the first with the dimensions of the inner
labels, the second with that of the new label. So a sum over the index of a product of linear
functions of the coupon and of its dual is the sum over the junctions of the same functions of
the bent junction and of its adjoint, which is the bend back of the junction read backwards. At
the last vertex of a triangle the bend carries the inverse spin of its second strand and the
bend back that spin.

## Main results

* `LatticeConjectures.Modular.qtrace_rightBend`, `LatticeConjectures.Modular.qtrace_leftBend`:
  a bend preserves the pairing by quantum traces.
* `LatticeConjectures.sum_couponPair_eq_sum_bendFirst`,
  `LatticeConjectures.sum_couponPair_eq_sum_bendMiddle`,
  `LatticeConjectures.sum_couponPair_eq_sum_bendLast`: the sum over a vertical index at the
  first, the middle and the last vertex of a triangle.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

noncomputable section

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A morphism with quantum trace zero against its own adjoint is zero. -/
theorem eq_zero_of_qtrace_comp_adjointHom {X Y : T.Obj} {f : X ⟶ Y}
    (h : qtrace (f ≫ adjointHom f) = 0) : f = 0 := by
  have hre : qtrace (f ≫ adjointHom f) =
      ((∑ a : M, T.qdim a * ∑ i, ∑ j, ‖f a i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [qtrace, Obj.comp_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_)
    exact (Complex.mul_conj' (f a i j))
  rw [hre, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (T.qdim_pos a).le (by positivity)] at h
  ext a i j
  have h1 := (mul_eq_zero.1 (h a (Finset.mem_univ a))).resolve_left (T.qdim_pos a).ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h1
  have h2 := h1 i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h2
  simpa using h2 j (Finset.mem_univ j)

/-- The morphisms between two objects form a space of finite dimension. -/
theorem finite_hom (X Y : T.Obj) : Module.Finite ℂ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℂ (∀ a : M, Matrix (X.carrier a) (Y.carrier a) ℂ))

/-- The quantum trace of two morphisms that share a simple leg, the second on the right. -/
theorem qtrace_whiskerRight_comp_pair {W : T.Obj} {b c : M}
    (h : W ⊗ simpleObj T b ⟶ W ⊗ simpleObj T b)
    (k : simpleObj T b ⊗ simpleObj T c ⟶ simpleObj T b ⊗ simpleObj T c) :
    qtrace (h ▷ simpleObj T c ≫ (α_ _ _ _).hom ≫ W ◁ k ≫ (α_ _ _ _).inv) =
      qtrace k / T.qdim b * qtrace h := by
  have hk : closeLabel c k = (qtrace k / T.qdim b) • 𝟙 (simpleObj T b) := by
    rw [← qtrace_closeLabel c k]
    conv_lhs => rw [eq_scalar_smul_id (closeLabel c k)]
    rw [qtrace_simpleObj, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (T.qdim_pos b).ne')]
  rw [← qtrace_closeLabel, ← comp_closeLabel, closeLabel_whiskerLeft, hk,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id,
    qtrace_smul]

/-- The quantum trace of two morphisms that share a simple leg, the first on the left. -/
theorem qtrace_pair_comp_whiskerLeft {W : T.Obj} {a b : M}
    (h : simpleObj T b ⊗ W ⟶ simpleObj T b ⊗ W)
    (k : simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T a ⊗ simpleObj T b) :
    qtrace (k ▷ W ≫ (α_ _ _ _).hom ≫ simpleObj T a ◁ h ≫ (α_ _ _ _).inv) =
      qtrace k * (qtrace h / T.qdim b) := by
  have simple : ∀ (w : M) (g : simpleObj T b ⊗ simpleObj T w ⟶ simpleObj T b ⊗ simpleObj T w),
      qtrace (k ▷ simpleObj T w ≫ (α_ _ _ _).hom ≫ simpleObj T a ◁ g ≫ (α_ _ _ _).inv) =
        qtrace k * (qtrace g / T.qdim b) := fun w g => by
    rw [← qtrace_closeLabel, ← comp_closeLabel, closeLabel_whiskerLeft,
      show closeLabel w g = (qtrace g / T.qdim b) • 𝟙 (simpleObj T b) by
        rw [← qtrace_closeLabel w g]
        conv_lhs => rw [eq_scalar_smul_id (closeLabel w g)]
        rw [qtrace_simpleObj,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (T.qdim_pos b).ne')],
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id,
      qtrace_smul, mul_comm]
  have hh : qtrace h = ∑ w : M, ∑ x : W.carrier w,
      qtrace (simpleObj T b ◁ component x ≫ h ≫ simpleObj T b ◁ coordinate x) := by
    conv_lhs => rw [← Category.comp_id h, ← whiskerLeft_id, ← sum_coordinate_comp_component W]
    simp only [whiskerLeft_sum, Preadditive.comp_sum, qtrace_sum, whiskerLeft_comp]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by
      rw [← Category.assoc, qtrace_comp_comm]
  rw [hh, Finset.sum_div, Finset.mul_sum]
  conv_lhs => rw [← Category.comp_id (k ▷ W ≫ _), ← whiskerLeft_id,
    ← sum_coordinate_comp_component W]
  simp only [whiskerLeft_sum, Preadditive.comp_sum, qtrace_sum, whiskerLeft_comp, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← simple, ← Category.assoc, qtrace_comp_comm]
  refine congrArg qtrace ?_
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  congr 1
  monoidal

/-- The last output of a morphism, bent down on the right by a cap. -/
def rightBend {A B : T.Obj} {b c : M} (e : simpleObj T b ⊗ simpleObj T c ⟶ 𝟙_ T.Obj)
    (f : A ⟶ B ⊗ simpleObj T b) : A ⊗ simpleObj T c ⟶ B :=
  f ▷ simpleObj T c ≫ (α_ _ _ _).hom ≫ B ◁ e ≫ (ρ_ B).hom

/-- The first output of a morphism, bent down on the left by a cap. -/
def leftBend {A B : T.Obj} {a b : M} (e : simpleObj T a ⊗ simpleObj T b ⟶ 𝟙_ T.Obj)
    (f : A ⟶ simpleObj T b ⊗ B) : simpleObj T a ⊗ A ⟶ B :=
  simpleObj T a ◁ f ≫ (α_ _ _ _).inv ≫ e ▷ B ≫ (λ_ B).hom

/-- A bend on the right preserves the pairing by quantum traces. -/
theorem qtrace_rightBend {A B : T.Obj} {b c : M}
    {e : simpleObj T b ⊗ simpleObj T c ⟶ 𝟙_ T.Obj}
    (he : qtrace (e ≫ adjointHom e) = (T.qdim b : ℂ)) (f g : A ⟶ B ⊗ simpleObj T b) :
    qtrace (rightBend e f ≫ adjointHom (rightBend e g)) = qtrace (f ≫ adjointHom g) := by
  have h1 := qtrace_whiskerRight_comp_pair (adjointHom g ≫ f) (e ≫ adjointHom e)
  rw [he, div_self (Complex.ofReal_ne_zero.2 (T.qdim_pos b).ne'), one_mul,
    qtrace_comp_comm (adjointHom g) f] at h1
  have h2 : rightBend e f ≫ adjointHom (rightBend e g) = f ▷ simpleObj T c ≫
      ((α_ _ _ _).hom ≫ B ◁ (e ≫ adjointHom e) ≫ (α_ _ _ _).inv) ≫
        adjointHom g ▷ simpleObj T c := by
    simp only [rightBend, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_rightUnitor, adjointHom_associator_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Iso.hom_inv_id_assoc]
  rw [← h1, h2, ← Category.assoc, qtrace_comp_comm, ← Category.assoc, ← comp_whiskerRight]

/-- A bend on the left preserves the pairing by quantum traces. -/
theorem qtrace_leftBend {A B : T.Obj} {a b : M}
    {e : simpleObj T a ⊗ simpleObj T b ⟶ 𝟙_ T.Obj}
    (he : qtrace (e ≫ adjointHom e) = (T.qdim b : ℂ)) (f g : A ⟶ simpleObj T b ⊗ B) :
    qtrace (leftBend e f ≫ adjointHom (leftBend e g)) = qtrace (f ≫ adjointHom g) := by
  have h1 := qtrace_pair_comp_whiskerLeft (adjointHom g ≫ f) (e ≫ adjointHom e)
  rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (T.qdim_pos b).ne'),
    qtrace_comp_comm (adjointHom g) f] at h1
  have h2 : leftBend e f ≫ adjointHom (leftBend e g) = simpleObj T a ◁ f ≫
      ((α_ _ _ _).inv ≫ (e ≫ adjointHom e) ▷ B ≫ (α_ _ _ _).hom) ≫
        simpleObj T a ◁ adjointHom g := by
    simp only [leftBend, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_leftUnitor, adjointHom_associator_inv, comp_whiskerRight,
      Category.assoc, Iso.hom_inv_id_assoc]
  rw [← h1, h2, ← Category.assoc, qtrace_comp_comm, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, qtrace_comp_comm]
  simp only [Category.assoc]
  rw [qtrace_comp_comm]
  simp only [Category.assoc]

/-- A bend on the right as a linear map. -/
def rightBendLin {A B : T.Obj} {b c : M} (e : simpleObj T b ⊗ simpleObj T c ⟶ 𝟙_ T.Obj) :
    (A ⟶ B ⊗ simpleObj T b) →ₗ[ℂ] (A ⊗ simpleObj T c ⟶ B) where
  toFun := rightBend e
  map_add' f g := by simp [rightBend, MonoidalPreadditive.add_whiskerRight]
  map_smul' k f := by simp [rightBend, MonoidalLinear.smul_whiskerRight]

/-- A bend on the left as a linear map. -/
def leftBendLin {A B : T.Obj} {a b : M} (e : simpleObj T a ⊗ simpleObj T b ⟶ 𝟙_ T.Obj) :
    (A ⟶ simpleObj T b ⊗ B) →ₗ[ℂ] (simpleObj T a ⊗ A ⟶ B) where
  toFun := leftBend e
  map_add' f g := by simp [leftBend, MonoidalPreadditive.whiskerLeft_add]
  map_smul' k f := by simp [leftBend, MonoidalLinear.whiskerLeft_smul]

/-- A linear map that preserves the pairing by quantum traces is injective. -/
theorem injective_of_qtrace_eq {X Y X' Y' : T.Obj} (L : (X ⟶ Y) →ₗ[ℂ] (X' ⟶ Y'))
    (h : ∀ f g, qtrace (L f ≫ adjointHom (L g)) = qtrace (f ≫ adjointHom g)) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun f hf => eq_zero_of_qtrace_comp_adjointHom ?_
  rw [← h f f, hf, Limits.zero_comp, qtrace_zero]

/-- Two maps that preserve the pairing by quantum traces, in opposite directions, are onto. -/
theorem surjective_of_qtrace_eq {X Y X' Y' : T.Obj} (L : (X ⟶ Y) →ₗ[ℂ] (X' ⟶ Y'))
    (h : ∀ f g, qtrace (L f ≫ adjointHom (L g)) = qtrace (f ≫ adjointHom g))
    (N : (X' ⟶ Y') →ₗ[ℂ] (X ⟶ Y))
    (hN : ∀ f g, qtrace (N f ≫ adjointHom (N g)) = qtrace (f ≫ adjointHom g)) :
    Function.Surjective L := by
  have := finite_hom X Y
  have := finite_hom X' Y'
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (injective_of_qtrace_eq L h))
    (LinearMap.finrank_le_finrank_of_injective (injective_of_qtrace_eq N hN)))).1
      (injective_of_qtrace_eq L h)

/-- The adjoint of a sum. -/
theorem adjointHom_add {X Y : T.Obj} (f g : X ⟶ Y) :
    adjointHom (f + g) = adjointHom f + adjointHom g :=
  funext fun a => Matrix.conjTranspose_add (f a) (g a)

/-- The bend back of a bend on the right preserves the pairing. -/
theorem qtrace_createBend {A B : T.Obj} {b c : M}
    {n : 𝟙_ T.Obj ⟶ simpleObj T b ⊗ simpleObj T c}
    (hn : qtrace (n ≫ adjointHom n) = (T.qdim b : ℂ)) (f g : A ⊗ simpleObj T b ⟶ B) :
    qtrace (((ρ_ A).inv ≫ A ◁ n ≫ (α_ _ _ _).inv ≫ f ▷ simpleObj T c) ≫
        adjointHom ((ρ_ A).inv ≫ A ◁ n ≫ (α_ _ _ _).inv ≫ g ▷ simpleObj T c)) =
      qtrace (f ≫ adjointHom g) := by
  have he : qtrace (adjointHom n ≫ adjointHom (adjointHom n)) = (T.qdim b : ℂ) := by
    rw [adjointHom_adjointHom, qtrace_comp_comm, hn]
  have h := qtrace_rightBend he (adjointHom g) (adjointHom f)
  rw [adjointHom_adjointHom, qtrace_comp_comm (adjointHom g), qtrace_comp_comm] at h
  rw [← h]
  simp only [rightBend, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_rightUnitor, adjointHom_rightUnitor_inv, adjointHom_associator_hom,
    adjointHom_associator_inv, adjointHom_adjointHom, Category.assoc]

/-- A bend on the right by a cap is onto when a cup turns it back. -/
theorem surjective_rightBend {A B : T.Obj} {b c : M}
    {e : simpleObj T b ⊗ simpleObj T c ⟶ 𝟙_ T.Obj} {n : 𝟙_ T.Obj ⟶ simpleObj T c ⊗ simpleObj T b}
    (he : qtrace (e ≫ adjointHom e) = (T.qdim b : ℂ))
    (hn : qtrace (n ≫ adjointHom n) = (T.qdim c : ℂ)) :
    Function.Surjective (rightBend (A := A) (B := B) e) :=
  surjective_of_qtrace_eq (rightBendLin e) (qtrace_rightBend he)
    { toFun := fun f => (ρ_ A).inv ≫ A ◁ n ≫ (α_ _ _ _).inv ≫ f ▷ _
      map_add' := fun f g => by simp [MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun k f => by simp [MonoidalLinear.smul_whiskerRight] }
    (qtrace_createBend hn)

/-- A bend on the left by a cap is onto when a cup turns it back. -/
theorem surjective_leftBend {A B : T.Obj} {a b : M}
    {e : simpleObj T a ⊗ simpleObj T b ⟶ 𝟙_ T.Obj} {n : 𝟙_ T.Obj ⟶ simpleObj T b ⊗ simpleObj T a}
    (he : qtrace (e ≫ adjointHom e) = (T.qdim b : ℂ))
    (hn : qtrace (n ≫ adjointHom n) = (T.qdim a : ℂ)) :
    Function.Surjective (leftBend (A := A) (B := B) e) := by
  have hn' : qtrace (adjointHom n ≫ adjointHom (adjointHom n)) = (T.qdim a : ℂ) := by
    rw [adjointHom_adjointHom, qtrace_comp_comm, hn]
  exact surjective_of_qtrace_eq (leftBendLin e) (qtrace_leftBend he)
    { toFun := fun f => adjointHom (leftBend (adjointHom n) (adjointHom f))
      map_add' := fun f g => by
        simp [leftBend, adjointHom_add, MonoidalPreadditive.whiskerLeft_add]
      map_smul' := fun k f => by
        simp [leftBend, adjointHom_smul, MonoidalLinear.whiskerLeft_smul] }
    fun f g => by
      change qtrace (adjointHom (leftBend _ (adjointHom f)) ≫
        adjointHom (adjointHom (leftBend _ (adjointHom g)))) = _
      rw [adjointHom_adjointHom, qtrace_comp_comm, qtrace_leftBend hn', adjointHom_adjointHom,
        qtrace_comp_comm]

/-- Two orthogonal families that span contract two linear functions alike. -/
theorem sum_mul_eq_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {X Y : T.Obj}
    (u : ι → (X ⟶ Y)) (m : ι → ℂ) (v : κ → (X ⟶ Y)) (n : κ → ℂ)
    (hu : ∀ i j, qtrace (u i ≫ adjointHom (u j)) = if i = j then m i else 0)
    (hv : ∀ i j, qtrace (v i ≫ adjointHom (v j)) = if i = j then n i else 0)
    (hm : ∀ i, m i ≠ 0) (hn : ∀ j, n j ≠ 0)
    (hus : ⊤ ≤ Submodule.span ℂ (Set.range u)) (hvs : ⊤ ≤ Submodule.span ℂ (Set.range v))
    (f : (X ⟶ Y) →ₗ[ℂ] ℂ) (g : (Y ⟶ X) →ₗ[ℂ] ℂ) :
    ∑ i, (m i)⁻¹ * (f (u i) * g (adjointHom (u i))) =
      ∑ j, (n j)⁻¹ * (f (v j) * g (adjointHom (v j))) := by
  have hexp : ∀ x, x = ∑ j, (qtrace (x ≫ adjointHom (v j)) / n j) • v j := fun x => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hvs (by trivial : x ∈ ⊤))
    conv_lhs => rw [← hc]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun k : ℂ => k • v j) ?_
    rw [← hc, Preadditive.sum_comp, qtrace_sum]
    simp [qtrace_smul, hv, hn j]
  have hexp' : ∀ j, adjointHom (v j) =
      ∑ i, (qtrace (u i ≫ adjointHom (v j)) / m i) • adjointHom (u i) := fun j => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hus (by trivial : v j ∈ ⊤))
    rw [← hc, adjointHom_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjointHom_smul]
    refine congrArg (fun k : ℂ => k • adjointHom (u i)) ?_
    simp [adjointHom_smul, Preadditive.comp_sum, qtrace_sum, qtrace_smul, hu,
      hm i]
  have hf : ∀ i, f (u i) = ∑ j, qtrace (u i ≫ adjointHom (v j)) / n j * f (v j) := fun i =>
    (congrArg f (hexp (u i))).trans (by simp [map_sum])
  have hg : ∀ j, g (adjointHom (v j)) =
      ∑ i, qtrace (u i ≫ adjointHom (v j)) / m i * g (adjointHom (u i)) := fun j =>
    (congrArg g (hexp' j)).trans (by simp [map_sum])
  simp only [hf, hg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end LatticeConjectures.Modular

namespace LatticeConjectures

open LatticeConjectures.Modular
open LatticeConjectures.Skein.Splittings (theoryCoupon theoryCouponDual)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The reversed coupon of the theory is the adjoint of the coupon. -/
theorem theoryCouponDual_eq_adjointHom {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    theoryCouponDual i = adjointHom (theoryCoupon i) := by
  simp [theoryCoupon, adjointHom_comp]

/-- The coupons of the theory are orthogonal, with the dimensions of their inner labels. -/
theorem qtrace_theoryCoupon {a b c d : M} (i j : Σ e, T.V a b e × T.V c d e) :
    qtrace (theoryCoupon i ≫ adjointHom (theoryCoupon j)) =
      if i = j then (T.qdim i.1 : ℂ) else 0 := by
  obtain ⟨e, α, β⟩ := i
  obtain ⟨e', α', β'⟩ := j
  simp only [theoryCoupon, adjointHom_comp, adjointHom_adjointHom, Category.assoc]
  by_cases he : e = e'
  · subst he
    rw [← Category.assoc (splitting β), FusionTheory.splitting_comp_adjointHom, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, qtrace_smul, qtrace_comp_comm,
      FusionTheory.splitting_comp_adjointHom, qtrace_smul_id_simpleObj]
    by_cases h1 : β = β' <;> by_cases h2 : α' = α <;> simp [h1, h2, Ne.symm]
  · have hne : (⟨e, α, β⟩ : Σ e, T.V a b e × T.V c d e) ≠ ⟨e', α', β'⟩ := fun h =>
      he (congrArg Sigma.fst h)
    rw [if_neg hne, ← Category.assoc (splitting β),
      hom_simpleObj_eq_zero he (splitting β ≫ _), Limits.zero_comp, Limits.comp_zero,
      qtrace_zero]

/-- The coupons of the theory span. -/
theorem span_theoryCoupon (a b c d : M) : (⊤ : Submodule ℂ
      (simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T c ⊗ simpleObj T d)) ≤
    Submodule.span ℂ (Set.range (theoryCoupon (T := T) (a := a) (b := b) (c := c) (d := d))) := by
  intro f _
  rw [← Category.id_comp f, ← sum_adjointHom_splitting_comp, Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [Preadditive.sum_comp]
  refine Submodule.sum_mem _ fun α _ => ?_
  rw [Category.assoc, ← Category.comp_id (splitting α ≫ f), ← sum_adjointHom_splitting_comp]
  simp only [Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun e' _ => Submodule.sum_mem _ fun β _ => ?_
  by_cases he : e = e'
  · subst he
    rw [← Category.assoc (splitting α ≫ f), eq_scalar_smul_id ((splitting α ≫ f) ≫ _),
      Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, α, β⟩, rfl⟩)
  · rw [← Category.assoc (splitting α ≫ f), hom_simpleObj_eq_zero he ((splitting α ≫ f) ≫ _),
      Limits.zero_comp, Limits.comp_zero]
    exact Submodule.zero_mem _

/-- The inclusions of the summands of one label are orthogonal, with the dimension of the label. -/
theorem qtrace_component {W : T.Obj} {A : M} (x y : W.carrier A) :
    qtrace (component x ≫ adjointHom (component y)) =
      if x = y then (T.qdim A : ℂ) else 0 := by
  rw [adjointHom_component, component_comp_coordinate, qtrace_smul_id_simpleObj]
  split_ifs <;> simp

/-- The inclusions of the summands of one label span. -/
theorem span_component (W : T.Obj) (A : M) : (⊤ : Submodule ℂ (simpleObj T A ⟶ W)) ≤
    Submodule.span ℂ (Set.range (component (X := W) (a := A))) := by
  intro f _
  rw [← Category.comp_id f, ← sum_coordinate_comp_component W]
  simp only [Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun x _ => ?_
  by_cases h : A = a
  · subst h
    rw [← Category.assoc, eq_scalar_smul_id (f ≫ coordinate x), Linear.smul_comp,
      Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [← Category.assoc, hom_simpleObj_eq_zero h (f ≫ coordinate x), Limits.zero_comp]
    exact Submodule.zero_mem _

/-- A sum over coupons of the theory is one over the image of an orthogonal family under an
isometry onto their space. -/
theorem sum_couponPair_eq_sum_map {κ : Type*} [Fintype κ] [DecidableEq κ] {X Y : T.Obj}
    {a b c d A : M} (v : κ → (X ⟶ Y))
    (hv : ∀ i j, qtrace (v i ≫ adjointHom (v j)) = if i = j then (T.qdim A : ℂ) else 0)
    (hvs : ⊤ ≤ Submodule.span ℂ (Set.range v))
    (L : (X ⟶ Y) →ₗ[ℂ] (simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T c ⊗ simpleObj T d))
    (hL : ∀ f g, qtrace (L f ≫ adjointHom (L g)) = qtrace (f ≫ adjointHom g))
    (hLs : Function.Surjective L)
    (F : (simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T c ⊗ simpleObj T d) →ₗ[ℂ] ℂ)
    (G : (simpleObj T c ⊗ simpleObj T d ⟶ simpleObj T a ⊗ simpleObj T b) →ₗ[ℂ] ℂ) :
    (T.qdim A : ℂ) * ∑ i, F (couponPair i).1 * G (couponPair i).2 =
      ∑ x, F (L (v x)) * G (adjointHom (L (v x))) := by
  have hA : (T.qdim A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (T.qdim_pos A).ne'
  simp only [couponPair, map_smul, smul_eq_mul, theoryCouponDual_eq_adjointHom,
    mul_left_comm (F _)]
  rw [sum_mul_eq_of_orthogonal _ (fun i => (T.qdim i.1 : ℂ)) (fun x => L (v x))
    (fun _ => (T.qdim A : ℂ)) qtrace_theoryCoupon (fun i j => by rw [hL, hv])
    (fun i => Complex.ofReal_ne_zero.2 (T.qdim_pos i.1).ne') (fun _ => hA)
    (span_theoryCoupon a b c d) ?_ F G, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun x _ => mul_inv_cancel_left₀ hA _
  · rw [Set.range_comp' L v, Submodule.span_image, ← LinearMap.range_eq_top.2 hLs,
      ← Submodule.map_top]
    exact Submodule.map_mono hvs

/-- Composition with a unitary isomorphism preserves the pairing by quantum traces. -/
theorem qtrace_comp_unitary {X Y Y' : T.Obj} {e : Y ≅ Y'} (he : IsUnitaryIso e) (f g : X ⟶ Y) :
    qtrace ((f ≫ e.hom) ≫ adjointHom (g ≫ e.hom)) = qtrace (f ≫ adjointHom g) := by
  rw [adjointHom_comp, Category.assoc, reassoc_of% he.hom_comp_adjoint]

section

open LocalModel

attribute [local instance] labelPairing labelPairingReverse

variable (x y a a' : M)

/-- The evaluation of a label with the other pairing is the adjoint of its coevaluation. -/
theorem qtrace_adjointHom_labelCoevaluation :
    qtrace (adjointHom (labelCoevaluation (T := T) x) ≫
        adjointHom (adjointHom (labelCoevaluation x))) =
      (T.qdim x : ℂ) := by
  rw [adjointHom_adjointHom, qtrace_comp_comm, labelCoevaluation_comp_adjointHom, qtrace_smul,
    qtrace_unit, mul_one]

/-- The loop of the annihilation of a label has the value of its dimension. -/
theorem qtrace_labelEvaluation :
    qtrace (labelEvaluation x ≫ adjointHom (labelEvaluation (T := T) x)) = (T.qdim x : ℂ) := by
  rw [qtrace_comp_comm, adjointHom_labelEvaluation_comp, qtrace_smul, qtrace_unit, mul_one]

/-- The adjoint of the reversed annihilation of a label is its creation. -/
theorem adjointHom_evaluation_reverse :
    adjointHom (ε_ (simpleObj T (T.dual x)) (simpleObj T x)) =
      η_ (simpleObj T x) (simpleObj T (T.dual x)) :=
  adjointHom_adjointHom _

/-- The adjoint of the reversed creation of a label is its annihilation. -/
theorem adjointHom_coevaluation_reverse :
    adjointHom (η_ (simpleObj T (T.dual x)) (simpleObj T x)) =
      ε_ (simpleObj T x) (simpleObj T (T.dual x)) :=
  adjointHom_adjointHom _

/-- The adjoint of the annihilation of a label is its reversed creation. -/
theorem adjointHom_evaluation_label :
    adjointHom (ε_ (simpleObj T x) (simpleObj T (T.dual x))) =
      η_ (simpleObj T (T.dual x)) (simpleObj T x) :=
  rfl

/-- The adjoint of the coupon of a junction at the first vertex is the coupon back. -/
theorem adjointHom_bendFirst {Q A A' : T.Obj}
    (f : A' ⟶ (simpleObj T (T.dual x) ⊗ Q) ⊗ A) :
    adjointHom (bendFirst (P' := simpleObj T x) f) = bendFirstBack (adjointHom f) := by
  simp [bendFirst, bendFirstBack, monoidalComp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_leftUnitor, adjointHom_evaluation_reverse]

/-- The adjoint of the coupon of a junction at the middle vertex is the coupon back. -/
theorem adjointHom_bendMiddle (B : T.Braiding) {P A A' : T.Obj}
    (g : (P ⊗ simpleObj T (T.dual y)) ⊗ A ⟶ A') :
    letI := B.braidedCategory
    adjointHom (bendMiddle (Q' := simpleObj T y) g) = bendMiddleBack (adjointHom g) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [bendMiddle, bendMiddleBack, monoidalComp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_rightUnitor_inv, adjointHom_braiding_hom B, adjointHom_coevaluation_reverse]

/-- The adjoint of the coupon of a junction at the last vertex is the coupon back. -/
theorem adjointHom_bendLast (B : T.Braiding) {Q A A' : T.Obj}
    (f : A' ⟶ (simpleObj T (T.dual x) ⊗ Q) ⊗ A) :
    letI := B.braidedCategory
    adjointHom (bendLast (P' := simpleObj T x) f) = bendLastBack (adjointHom f) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [bendLast, bendLastBack, monoidalComp, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_associator_hom, adjointHom_associator_inv,
    adjointHom_rightUnitor, adjointHom_braiding_inv B, adjointHom_evaluation_label]

/-- **The side face at the first vertex.** A sum over a vertical index is the sum over the
junctions of the strands with the label at the top into the one at the bottom, bent. -/
theorem sum_couponPair_eq_sum_bendFirst
    (F : (simpleObj T x ⊗ simpleObj T a' ⟶ simpleObj T y ⊗ simpleObj T a) →ₗ[ℂ] ℂ)
    (G : (simpleObj T y ⊗ simpleObj T a ⟶ simpleObj T x ⊗ simpleObj T a') →ₗ[ℂ] ℂ) :
    (T.qdim a' : ℂ) * ∑ i, F (couponPair i).1 * G (couponPair i).2 =
      ∑ J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier a',
        F (bendFirst (component J)) * G (bendFirstBack (coordinate J)) := by
  let e : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a ≅
      simpleObj T (T.dual x) ⊗ (simpleObj T y ⊗ simpleObj T a) := α_ _ _ _
  have he : IsUnitaryIso e := isUnitaryIso_associator _ _ _
  let c := adjointHom (labelCoevaluation (T := T) x)
  have hc : qtrace (c ≫ adjointHom c) = (T.qdim (T.dual x) : ℂ) := by
    rw [T.qdim_dual, qtrace_adjointHom_labelCoevaluation]
  have hn : qtrace (adjointHom (labelEvaluation (T := T) x) ≫
      adjointHom (adjointHom (labelEvaluation x))) = (T.qdim x : ℂ) := by
    rw [adjointHom_adjointHom, qtrace_comp_comm, qtrace_labelEvaluation]
  have key : ∀ f : simpleObj T a' ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a,
      bendFirst f = leftBend c (f ≫ e.hom) := fun f => by
    simp [bendFirst, leftBend, monoidalComp, e]
    rfl
  simp only [← adjointHom_component, ← adjointHom_bendFirst, key]
  exact sum_couponPair_eq_sum_map _ qtrace_component (span_component _ _)
    ((leftBendLin c).comp (Linear.rightComp ℂ _ e.hom))
    (fun f g => (qtrace_leftBend hc _ _).trans (qtrace_comp_unitary he f g))
    (fun k => by
      obtain ⟨j, rfl⟩ := surjective_leftBend hc hn k
      exact ⟨j ≫ e.inv, congrArg (leftBend _) (by simp)⟩) F G

/-- **The side face at the middle vertex.** -/
theorem sum_couponPair_eq_sum_bendMiddle (B : T.Braiding)
    (F : (simpleObj T x ⊗ simpleObj T a ⟶ simpleObj T a' ⊗ simpleObj T y) →ₗ[ℂ] ℂ)
    (G : (simpleObj T a' ⊗ simpleObj T y ⟶ simpleObj T x ⊗ simpleObj T a) →ₗ[ℂ] ℂ) :
    letI := B.braidedCategory
    (T.qdim a' : ℂ) * ∑ i, F (couponPair i).1 * G (couponPair i).2 =
      ∑ J : ((simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a).carrier a',
        F (bendMiddle (coordinate J)) * G (bendMiddleBack (component J)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let e : (simpleObj T x ⊗ simpleObj T a) ⊗ simpleObj T (T.dual y) ≅
      (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm
  have he : IsUnitaryIso e := (isUnitaryIso_associator _ _ _).trans
    ((IsUnitaryIso.whiskerLeft (B.isUnitaryIso_braidIso _ _) _).trans
      (isUnitaryIso_associator _ _ _).symm)
  let n := adjointHom (labelEvaluation (T := T) y)
  have hn : qtrace (n ≫ adjointHom n) = (T.qdim (T.dual y) : ℂ) := by
    rw [adjointHom_adjointHom, qtrace_comp_comm, qtrace_labelEvaluation, T.qdim_dual]
  let L : (((simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a) ⟶ simpleObj T a') →ₗ[ℂ]
      (simpleObj T x ⊗ simpleObj T a ⟶ simpleObj T a' ⊗ simpleObj T y) :=
    { toFun := fun k => (ρ_ _).inv ≫ _ ◁ n ≫ (α_ _ _ _).inv ≫ (e.hom ≫ k) ▷ _
      map_add' := fun k k' => by simp [MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun c k => by simp [MonoidalLinear.smul_whiskerRight] }
  have key : ∀ g : (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a ⟶ simpleObj T a',
      bendMiddle g = L g := fun g => by
    simp [bendMiddle, monoidalComp, L, e, n]
    rfl
  have hback : ∀ J : ((simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a).carrier a',
      bendMiddleBack (component J) = adjointHom (bendMiddle (coordinate J)) := fun J => by
    rw [adjointHom_bendMiddle, ← adjointHom_component, adjointHom_adjointHom]
  simp only [hback, key]
  refine sum_couponPair_eq_sum_map _ (fun i j => ?_) ?_ L (fun f g => ?_) (fun k => ?_) F G
  · rw [← adjointHom_component, ← adjointHom_component, adjointHom_adjointHom, qtrace_comp_comm]
    exact (qtrace_component j i).trans (by simp [eq_comm])
  · intro f _
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1
      (span_component _ _ (by trivial : adjointHom f ∈ ⊤))
    rw [← adjointHom_adjointHom f, ← hc, adjointHom_sum]
    exact Submodule.sum_mem _ fun J _ => by
      rw [adjointHom_smul, adjointHom_component]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)
  · refine (qtrace_createBend hn _ _).trans ?_
    have he' : adjointHom e.hom = e.inv := he
    rw [adjointHom_comp, he', qtrace_comp_comm, Category.assoc, Iso.inv_hom_id_assoc,
      qtrace_comp_comm]
  · obtain ⟨j, hj⟩ := surjective_rightBend (e := adjointHom n) (n := labelCoevaluation (T := T) y)
      (by rw [adjointHom_adjointHom, qtrace_labelEvaluation, T.qdim_dual])
      (by rw [labelCoevaluation_comp_adjointHom, qtrace_smul, qtrace_unit, mul_one])
      (adjointHom k)
    refine ⟨e.inv ≫ adjointHom j, ?_⟩
    rw [← adjointHom_adjointHom k, ← hj]
    change (ρ_ _).inv ≫ _ ≫ _ ≫ (e.hom ≫ e.inv ≫ _) ▷ _ = _
    simp [rightBend, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_rightUnitor, adjointHom_associator_hom, adjointHom_associator_inv]

/-- **The side face at the last vertex.** The bend carries the inverse spin of the second strand,
the bend back that spin. -/
theorem sum_couponPair_eq_sum_bendLast (B : T.Braiding)
    (F : (simpleObj T a' ⊗ simpleObj T x ⟶ simpleObj T a ⊗ simpleObj T y) →ₗ[ℂ] ℂ)
    (G : (simpleObj T a ⊗ simpleObj T y ⟶ simpleObj T a' ⊗ simpleObj T x) →ₗ[ℂ] ℂ) :
    letI := B.braidedCategory
    (T.qdim a' : ℂ) * ∑ i, F (couponPair i).1 * G (couponPair i).2 =
      ∑ J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier a',
        F ((T.topologicalSpin B y)⁻¹ • bendLast (component J)) *
          G (T.topologicalSpin B y • bendLastBack (coordinate J)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let e : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a ≅
      (simpleObj T a ⊗ simpleObj T y) ⊗ simpleObj T (T.dual x) :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _).symm ≪≫ (β_ _ _).symm
  have he : IsUnitaryIso e := (isUnitaryIso_associator _ _ _).trans
    ((IsUnitaryIso.whiskerLeft (B.isUnitaryIso_braidIso _ _).symm _).trans
      (B.isUnitaryIso_braidIso _ _).symm)
  have hc : qtrace (labelEvaluation x ≫ adjointHom (labelEvaluation (T := T) x)) =
      (T.qdim (T.dual x) : ℂ) := by
    rw [qtrace_labelEvaluation, T.qdim_dual]
  have hn : qtrace (labelCoevaluation x ≫ adjointHom (labelCoevaluation (T := T) x)) =
      (T.qdim x : ℂ) := by
    rw [labelCoevaluation_comp_adjointHom, qtrace_smul, qtrace_unit, mul_one]
  have key : ∀ f : simpleObj T a' ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a,
      bendLast f = rightBend (labelEvaluation x) (f ≫ e.hom) := fun f => by
    simp [bendLast, rightBend, monoidalComp, e]
    rfl
  have hs : T.topologicalSpin B y ≠ 0 := fun h => by simpa [h] using B.norm_topologicalSpin y
  simp only [map_smul, smul_eq_mul, ← adjointHom_component, ← adjointHom_bendLast, key,
    mul_mul_mul_comm _ (F _), inv_mul_cancel₀ hs, one_mul]
  exact sum_couponPair_eq_sum_map _ qtrace_component (span_component _ _)
    ((rightBendLin (labelEvaluation x)).comp (Linear.rightComp ℂ _ e.hom))
    (fun f g => (qtrace_rightBend hc _ _).trans (qtrace_comp_unitary he f g))
    (fun k => by
      obtain ⟨j, rfl⟩ := surjective_rightBend hc hn k
      exact ⟨j ≫ e.inv, congrArg (rightBend _) (by simp)⟩) F G

end

end LatticeConjectures

end
