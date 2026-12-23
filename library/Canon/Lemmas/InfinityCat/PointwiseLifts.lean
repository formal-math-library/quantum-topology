import Canon.DerivedGeometry.AffineMorphism
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Lifts of a homotopy along a left fibration, functorially

For a homotopy `H` in `B`, a simplicial set `K` over its source and a lift `m` of its start to a
left fibration `p : Z ⟶ B`, the pairs of a simplex of `K` and a lift of `H` there starting at `m`
form a simplicial set that projects to `K` by a trivial fibration and is functorial in `K` and `Z`.

## Main definitions and results

* `InfinityCat.pointwiseLifts`, with `source`, `homotopy`, `lift`, `hom_ext` and `map`;
* `InfinityCat.pointwiseLifts.trivialFibrations_source`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

variable {A B K Z : SSet.{u}} (p : Z ⟶ B) (H : A ⊗ Δ[1] ⟶ B) (a : K ⟶ A) (m : K ⟶ Z)

/-- The homotopy as a family of edges. -/
abbrev homotopyEdges : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) A).hom ≫ H)

/-- The simplices of `K` with a lift of the homotopy that starts at `m`. -/
def pointwiseLifts : (K ⊗ (ihom (Δ[1] : SSet.{u})).obj Z).Subcomplex :=
  DerivedGeometry.fibreProduct (lift m (a ≫ homotopyEdges H))
    (lift (evalVertex Z (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ((ihom (Δ[1] : SSet.{u})).map p))

namespace pointwiseLifts

variable {p H a m}

/-- The simplex of `K`. -/
def source : (pointwiseLifts p H a m : SSet.{u}) ⟶ K :=
  (pointwiseLifts p H a m).ι ≫ fst _ _

/-- The lift, as a homotopy. -/
def homotopy : (pointwiseLifts p H a m : SSet.{u}) ⊗ Δ[1] ⟶ Z :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry ((pointwiseLifts p H a m).ι ≫ snd _ _)

theorem condition :
    (pointwiseLifts p H a m).ι ≫ fst _ _ ≫ lift m (a ≫ homotopyEdges H) =
      (pointwiseLifts p H a m).ι ≫ snd _ _ ≫
        lift (evalVertex Z (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
          ((ihom (Δ[1] : SSet.{u})).map p) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact x.2

theorem ι₀_braiding (T : SSet.{u}) :
    ι₀ ≫ (β_ T (Δ[1] : SSet.{u})).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 T) := by
  ext <;> rfl

theorem ι₀_braiding_uncurry {T : SSet.{u}} (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj Z) :
    ι₀ ≫ (β_ T (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry g =
      g ≫ evalVertex Z (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  rw [reassoc_of% (ι₀_braiding T), MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    Category.id_comp, evalVertex, comp_lift_assoc, comp_const, Category.comp_id]

/-- The lift starts at `m`. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy = source (p := p) (H := H) (a := a) (m := m) ≫ m := by
  have h := congrArg (· ≫ fst _ _) (condition (p := p) (H := H) (a := a) (m := m))
  simp only [Category.assoc, lift_fst] at h
  rw [homotopy, ι₀_braiding_uncurry, source, Category.assoc, Category.assoc, h]

/-- The lift is over the homotopy. -/
theorem homotopy_comp :
    homotopy (p := p) (H := H) (a := a) (m := m) ≫ p = (source ≫ a) ▷ Δ[1] ≫ H := by
  have h := congrArg (· ≫ snd _ _) (condition (p := p) (H := H) (a := a) (m := m))
  simp only [Category.assoc, lift_snd] at h
  apply (cancel_epi (β_ (Δ[1] : SSet.{u}) _).hom).1
  rw [homotopy, Category.assoc, SymmetricCategory.symmetry_assoc,
    ← MonoidalClosed.uncurry_natural_right,
    Category.assoc, ← h, source, Category.assoc, ← Category.assoc (pointwiseLifts p H a m).ι,
    ← Category.assoc ((pointwiseLifts p H a m).ι ≫ fst _ _), MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, BraidedCategory.braiding_naturality_right_assoc]
  simp only [Category.assoc]

/-- The ends of the lifts. -/
def target : (pointwiseLifts p H a m : SSet.{u}) ⟶ Z :=
  ι₁ ≫ homotopy

/-- The ends lie over the end of the homotopy. -/
theorem target_comp :
    target (p := p) (H := H) (a := a) (m := m) ≫ p = source ≫ a ≫ ι₁ ≫ H := by
  rw [target, Category.assoc, homotopy_comp, ι₁_comp_assoc, Category.assoc]

/-- Maps into the lifts are simplices of `K` with lifts. -/
theorem exists_lift {T : SSet.{u}} (b : T ⟶ K) (L : T ⊗ Δ[1] ⟶ Z) (h₀ : ι₀ ≫ L = b ≫ m)
    (h : L ≫ p = (b ≫ a) ▷ Δ[1] ≫ H) :
    ∃ l : T ⟶ (pointwiseLifts p H a m : SSet.{u}), l ≫ source = b ∧ l ▷ Δ[1] ≫ homotopy = L := by
  let l₂ : T ⟶ (ihom (Δ[1] : SSet.{u})).obj Z :=
    MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) T).hom ≫ L)
  have hl : b ≫ lift m (a ≫ homotopyEdges H) =
      l₂ ≫ lift (evalVertex Z (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        ((ihom (Δ[1] : SSet.{u})).map p) := by
    rw [comp_lift, comp_lift]
    congr 1
    · rw [← h₀, ← ι₀_braiding_uncurry, MonoidalClosed.uncurry_curry,
        SymmetricCategory.symmetry_assoc]
    · rw [← MonoidalClosed.curry_natural_right, ← Category.assoc b,
        ← MonoidalClosed.curry_natural_left]
      congr 1
      rw [Category.assoc, h, BraidedCategory.braiding_naturality_right_assoc]
  have hr : Subcomplex.range (lift b l₂) ≤ pointwiseLifts p H a m := by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl d) x
  refine ⟨Subcomplex.lift _ hr, ?_, ?_⟩
  · rw [source, Subcomplex.lift_ι_assoc, lift_fst]
  · rw [homotopy, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι_assoc, lift_snd,
      MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Maps into the lifts are determined by their simplices and lifts. -/
theorem hom_ext {T : SSet.{u}} {l l' : T ⟶ (pointwiseLifts p H a m : SSet.{u})}
    (h : l ≫ source = l' ≫ source) (h' : l ▷ Δ[1] ≫ homotopy = l' ▷ Δ[1] ≫ homotopy) : l = l' := by
  refine (cancel_mono (pointwiseLifts p H a m).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [source, Category.assoc] using h
  · simp only [homotopy, BraidedCategory.braiding_naturality_left_assoc,
      cancel_epi, ← MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_injective.eq_iff]
      at h'
    simpa only [Category.assoc] using h'

/-- **The simplices with lifts project to `K` by a trivial fibration.** -/
theorem trivialFibrations_source (hp : leftFibrations p) (hm : m ≫ p = a ≫ ι₀ ≫ H) :
    trivialFibrations (source (p := p) (H := H) (a := a) (m := m)) := by
  intro T U i hi
  have : Mono i := hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨L, hL, hLi, hL₀⟩ := leftFibrations.exists_homotopy_lift hp i ((b ≫ a) ▷ Δ[1] ≫ H)
    (t ▷ Δ[1] ≫ homotopy) (b ≫ m)
    (by rw [Category.assoc, homotopy_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← Category.assoc t, sq.w, Category.assoc])
    (by rw [Category.assoc, hm, ι₀_comp_assoc, Category.assoc])
    (by rw [← reassoc_of% sq.w, ← ι₀_homotopy, ι₀_comp_assoc])
  obtain ⟨l, hl, hlL⟩ := exists_lift b L hL₀ hL
  refine ⟨⟨⟨l, hom_ext (by rw [Category.assoc, hl, sq.w]) ?_, hl⟩⟩⟩
  rw [comp_whiskerRight_assoc, hlL, hLi]

section Map

variable {K' Z' : SSet.{u}} {p' : Z' ⟶ B} {a' : K' ⟶ A} {m' : K' ⟶ Z'}
  (φ : K ⟶ K') (ψ : Z ⟶ Z') (hψ : ψ ≫ p' = p) (ha : φ ≫ a' = a) (hm : m ≫ ψ = φ ≫ m')

include hψ ha hm in
theorem exists_map :
    ∃ l : (pointwiseLifts p H a m : SSet.{u}) ⟶ (pointwiseLifts p' H a' m' : SSet.{u}),
      l ≫ source = source ≫ φ ∧ l ▷ Δ[1] ≫ homotopy = homotopy ≫ ψ := by
  refine exists_lift _ _ ?_ ?_
  · rw [reassoc_of% ι₀_homotopy, hm, Category.assoc]
  · rw [Category.assoc, hψ, homotopy_comp, Category.assoc, ha]

/-- The map of lifts induced by maps of the simplices and of the left fibrations. -/
def map : (pointwiseLifts p H a m : SSet.{u}) ⟶ (pointwiseLifts p' H a' m' : SSet.{u}) :=
  (exists_map φ ψ hψ ha hm).choose

theorem map_source : map (H := H) φ ψ hψ ha hm ≫ source = source ≫ φ :=
  (exists_map φ ψ hψ ha hm).choose_spec.1

theorem map_homotopy : map (H := H) φ ψ hψ ha hm ▷ Δ[1] ≫ homotopy = homotopy ≫ ψ :=
  (exists_map φ ψ hψ ha hm).choose_spec.2

theorem map_target : map (H := H) φ ψ hψ ha hm ≫ target = target ≫ ψ := by
  rw [target, target, Category.assoc, ← map_homotopy φ ψ hψ ha hm, ← ι₁_comp_assoc]

end Map

end pointwiseLifts

end InfinityCat

end
