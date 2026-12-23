import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Homotopy fibre products over a simplicial set with only constant paths

A simplicial set has only constant paths when every map into it from a cylinder `Δ[1] ⊗ K`
factors through the projection to `K`; discrete simplicial sets and their products are of this
kind. Over such a base the homotopy fibre product of two maps is isomorphic to their strict
pullback. Consequently the comparison map of a commuting square of discrete simplicial sets into
the homotopy fibre product is a weak homotopy equivalence exactly when the underlying square of
types is a pullback square.

## Main results

* `HigherCat.HasConstantPaths`: the simplicial sets with only constant paths, with
  `hasConstantPaths_discrete` and `HasConstantPaths.tensor`.
* `HigherCat.pullbackIsoHoPullback`: `pullback f g ≅ hoPullback f g` over a base with only
  constant paths.
* `HigherCat.IsWeakEquivalence.bijective_mapπ₀`, `HigherCat.isWeakEquivalence_discrete_map_iff`:
  weak homotopy equivalences and connected components.
* `HigherCat.exists_isWeakEquivalence_hoPullback_lift_discrete_iff`: the squares of discrete
  simplicial sets whose comparison map is a weak homotopy equivalence are the pullback squares
  of types.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {S : Type u} {K C W X Y Z : SSet.{u}}

/-! ### Weak homotopy equivalences and discrete simplicial sets -/

/-- A weak homotopy equivalence of simplicial sets induces a bijection on connected
components. -/
theorem IsWeakEquivalence.bijective_mapπ₀ {K L : SSet.{u}} {f : K ⟶ L}
    (hf : IsWeakEquivalence f) : Function.Bijective (SSet.mapπ₀ f) :=
  bijective_mapπ₀_of_bijective_precomp fun S => hf (discrete.obj S)

/-- A map between discrete simplicial sets is a weak homotopy equivalence exactly when the
underlying function is bijective. -/
theorem isWeakEquivalence_discrete_map_iff {S T : Type u} (f : S → T) :
    IsWeakEquivalence (discrete.map (↾f)) ↔ Function.Bijective f :=
  bijective_precomp_discrete_map_iff f

/-! ### Maps out of a product with a connected factor -/

/-- Two maps into a discrete simplicial set that agree on vertices are equal. -/
theorem discrete_hom_ext {φ ψ : K ⟶ discrete.obj S}
    (h : ∀ x : K _⦋0⦌, φ.app _ x = ψ.app _ x) : φ = ψ := by
  apply discreteHomEquiv.injective
  funext c
  induction c with | _ x
  exact h x

/-- A map from a product `C ⊗ K` into a discrete simplicial set takes the same value on two
vertices `(c, k)` and `(c', k)` when `C` is preconnected. -/
theorem discrete_app_tensor_left [C.IsPreconnected] (Φ : C ⊗ K ⟶ discrete.obj S)
    (c c' : C _⦋0⦌) (k : K _⦋0⦌) :
    Φ.app (op ⦋0⦌) (c, k) = Φ.app (op ⦋0⦌) (c', k) := by
  let g : SSet.π₀ C → S := SSet.π₀.lift (fun c => Φ.app (op ⦋0⦌) (c, k)) (by
    intro c₀ c₁ e
    refine discrete_app_edge Φ (x₀ := (c₀, k)) (x₁ := (c₁, k))
      (SSet.Edge.mk (X := C ⊗ K) (e.edge, K.σ 0 k) ?_ ?_)
    · exact Prod.ext e.src_eq (SSet.δ_comp_σ_succ_apply (0 : Fin 1) k)
    · exact Prod.ext e.tgt_eq (SSet.δ_comp_σ_self_apply (0 : Fin 1) k))
  change g (SSet.π₀.mk c) = g (SSet.π₀.mk c')
  rw [Subsingleton.elim (SSet.π₀.mk c) (SSet.π₀.mk c')]

/-- A map from a product `C ⊗ K` with `C` preconnected into a discrete simplicial set factors
through the projection to `K`: it is determined by its restriction to `{c} ⊗ K` for any vertex
`c` of `C`. -/
theorem discrete_tensor_left_eq [C.IsPreconnected] (Φ : C ⊗ K ⟶ discrete.obj S) (c : C _⦋0⦌) :
    Φ = snd C K ≫ lift (SSet.const c) (𝟙 K) ≫ Φ := by
  apply discrete_hom_ext
  rintro ⟨c', k⟩
  refine (discrete_app_tensor_left Φ c' c k).trans ?_
  change Φ.app (op ⦋0⦌) (c, k) = Φ.app (op ⦋0⦌) (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c, k)
  rw [SimplexCategory.const_eq_id]
  simp

/-- The standard simplices are connected: every vertex is a vertex of the top simplex. -/
instance stdSimplex_isConnected (n : ℕ) : (Δ[n] : SSet.{u}).IsConnected := by
  rw [SSet.isConnected_iff]
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b
  induction a with | _ a
  induction b with | _ b
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
  exact π₀_mk_vertex_eq (K := Δ[n]) (n := ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) i j

/-! ### Simplicial sets with only constant paths -/

/-- A simplicial set `Z` has only constant paths when every map `Δ[1] ⊗ K ⟶ Z` factors through
the projection to `K`: it equals its restriction to the end `{0} ⊗ K` of the cylinder, composed
with the projection. -/
def HasConstantPaths (Z : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (Φ : Δ[1] ⊗ K ⟶ Z),
    Φ = snd Δ[1] K ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ Φ

/-- A discrete simplicial set has only constant paths. -/
theorem hasConstantPaths_discrete (S : Type u) : HasConstantPaths (discrete.obj S) :=
  fun _ Φ => discrete_tensor_left_eq Φ _

/-- A product of two simplicial sets with only constant paths has only constant paths. -/
theorem HasConstantPaths.tensor {Z Z' : SSet.{u}} (hZ : HasConstantPaths Z)
    (hZ' : HasConstantPaths Z') : HasConstantPaths (Z ⊗ Z') := by
  intro K Φ
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc] using hZ K (Φ ≫ fst Z Z')
  · simpa only [Category.assoc] using hZ' K (Φ ≫ snd Z Z')

/-- In a simplicial set with only constant paths, a map from a cylinder `Δ[1] ⊗ K` equals its
restriction to `{c} ⊗ K` composed with the projection, for every vertex `c` of `Δ[1]`. -/
theorem HasConstantPaths.eq_snd_comp (hZ : HasConstantPaths Z) (Φ : Δ[1] ⊗ K ⟶ Z)
    (c : (Δ[1] : SSet.{u}) _⦋0⦌) :
    Φ = snd Δ[1] K ≫ lift (SSet.const c) (𝟙 K) ≫ Φ := by
  have h := hZ K Φ
  have h' : lift (SSet.const c) (𝟙 K) ≫ Φ =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ Φ := by
    conv_lhs => rw [h]
    rw [← Category.assoc, lift_snd, Category.id_comp]
  rw [h']
  exact h

/-- In the path space of a simplicial set with only constant paths, every path is the constant
path at its end point `i`, for both `i = 0` and `i = 1`. -/
theorem HasConstantPaths.ev_comp_const (hZ : HasConstantPaths Z) (i : Fin 2) :
    pathSpace.ev Z i ≫ pathSpace.const Z = 𝟙 (pathSpace Z) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev, whiskerLeft_snd, pathSpace.ev]
  exact (hZ.eq_snd_comp _ _).symm

/-- In the path space of a simplicial set with only constant paths the two end point maps
agree. -/
theorem HasConstantPaths.ev_eq (hZ : HasConstantPaths Z) (i j : Fin 2) :
    pathSpace.ev Z i = pathSpace.ev Z j := by
  have h : (pathSpace.ev Z i ≫ pathSpace.const Z) ≫ pathSpace.ev Z j = pathSpace.ev Z j := by
    rw [hZ.ev_comp_const, Category.id_comp]
  rw [Category.assoc, pathSpace.const_ev, Category.comp_id] at h
  exact h

/-! ### The homotopy fibre product over a base with only constant paths -/

section

variable (hZ : HasConstantPaths Z) (f : X ⟶ Z) (g : Y ⟶ Z)

include hZ in
/-- Over a base with only constant paths, the two projections of the homotopy fibre product
form a commuting square with the two legs of the cospan. -/
theorem HasConstantPaths.hoPullback_condition :
    hoPullback.fst f g ≫ f = hoPullback.snd f g ≫ g := by
  rw [hoPullback.condition₀, hoPullback.condition₁, hZ.ev_eq 0 1]

/-- Over a base with only constant paths, the strict pullback is isomorphic to the homotopy
fibre product, by the comparison map (constant paths); the inverse forgets the path. -/
noncomputable def pullbackIsoHoPullback : pullback f g ≅ hoPullback f g where
  hom := hoPullback.lift pullback.condition
  inv := pullback.lift (hoPullback.fst f g) (hoPullback.snd f g) (hZ.hoPullback_condition f g)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hoPullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hoPullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply hoPullback.hom_ext
    · rw [Category.assoc, hoPullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, hoPullback.lift_snd, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, hoPullback.lift_path, pullback.lift_fst_assoc, Category.id_comp,
        ← Category.assoc, hoPullback.condition₀, Category.assoc, hZ.ev_comp_const,
        Category.comp_id]

/-- Over a base with only constant paths, the comparison map of a commuting square into the
homotopy fibre product factors as the induced map into the strict pullback followed by an
isomorphism. -/
theorem pullback_lift_comp_pullbackIsoHoPullback {a : W ⟶ X} {b : W ⟶ Y}
    (w : a ≫ f = b ≫ g) :
    pullback.lift a b w ≫ (pullbackIsoHoPullback hZ f g).hom = hoPullback.lift w := by
  apply hoPullback.hom_ext
  · rw [Category.assoc, pullbackIsoHoPullback, hoPullback.lift_fst, hoPullback.lift_fst,
      pullback.lift_fst]
  · rw [Category.assoc, pullbackIsoHoPullback, hoPullback.lift_snd, hoPullback.lift_snd,
      pullback.lift_snd]
  · rw [Category.assoc, pullbackIsoHoPullback, hoPullback.lift_path,
      hoPullback.lift_path, pullback.lift_fst_assoc]

include hZ in
/-- Over a base with only constant paths, the comparison map of a commuting square into the
homotopy fibre product is a weak homotopy equivalence exactly when the induced map into the
strict pullback is one. -/
theorem HasConstantPaths.isWeakEquivalence_hoPullback_lift_iff {a : W ⟶ X} {b : W ⟶ Y}
    (w : a ≫ f = b ≫ g) :
    IsWeakEquivalence (hoPullback.lift w) ↔ IsWeakEquivalence (pullback.lift a b w) := by
  rw [← pullback_lift_comp_pullbackIsoHoPullback hZ f g w]
  constructor
  · intro h
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h
  · intro h
    exact h.comp (isWeakEquivalence_of_isIso _)

end

/-! ### Squares of discrete simplicial sets -/

section

variable {A B C D : Type u} (a : A ⟶ B) (b : A ⟶ C) (f : B ⟶ D) (g : C ⟶ D)

/-- A map between discrete simplicial sets is a weak homotopy equivalence exactly when the
underlying morphism of types is an isomorphism. -/
theorem isWeakEquivalence_discrete_map_iff_isIso (φ : A ⟶ B) :
    IsWeakEquivalence (discrete.map φ) ↔ IsIso φ := by
  rw [isIso_iff_bijective]
  exact isWeakEquivalence_discrete_map_iff φ

/-- The discrete simplicial set functor is faithful. -/
theorem discrete_map_injective {φ ψ : A ⟶ B} (h : discrete.map φ = discrete.map ψ) : φ = ψ :=
  congrArg (fun θ : discrete.obj A ⟶ discrete.obj B => θ.app (op ⦋0⦌)) h

/-- A square of discrete simplicial sets commutes with comparison map into the homotopy fibre
product a weak homotopy equivalence exactly when the underlying square of types is a pullback
square. -/
theorem exists_isWeakEquivalence_hoPullback_lift_discrete_iff :
    (∃ w : discrete.map a ≫ discrete.map f = discrete.map b ≫ discrete.map g,
        IsWeakEquivalence (hoPullback.lift w)) ↔
      IsPullback a b f g := by
  have key : ∀ (w₀ : a ≫ f = b ≫ g)
      (w : discrete.map a ≫ discrete.map f = discrete.map b ≫ discrete.map g),
      IsWeakEquivalence (hoPullback.lift w) ↔ IsIso (pullback.lift a b w₀) := by
    intro w₀ w
    rw [(hasConstantPaths_discrete D).isWeakEquivalence_hoPullback_lift_iff,
      ← isWeakEquivalence_discrete_map_iff_isIso]
    have e : discrete.map (pullback.lift a b w₀) ≫ pullbackComparison discrete f g =
        pullback.lift (discrete.map a) (discrete.map b) w :=
      map_lift_pullbackComparison discrete f g w₀
    rw [← e]
    constructor
    · intro h
      exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h
    · intro h
      exact h.comp (isWeakEquivalence_of_isIso _)
  constructor
  · rintro ⟨w, hw⟩
    have w₀ : a ≫ f = b ≫ g := discrete_map_injective (by simpa using w)
    have := (key w₀ w).1 hw
    exact IsPullback.of_iso_pullback ⟨w₀⟩ (asIso (pullback.lift a b w₀))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · intro h
    have w : discrete.map a ≫ discrete.map f = discrete.map b ≫ discrete.map g := by
      rw [← Functor.map_comp, h.w, Functor.map_comp]
    refine ⟨w, (key h.w w).2 ?_⟩
    have : pullback.lift a b h.w = h.isoPullback.hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, h.isoPullback_hom_fst]
      · rw [pullback.lift_snd, h.isoPullback_hom_snd]
    rw [this]
    infer_instance

/-- A square of discrete simplicial sets commutes with comparison map into the homotopy fibre
product a weak homotopy equivalence exactly when the underlying square of functions commutes
and every compatible pair of elements comes from exactly one element of the corner. -/
theorem exists_isWeakEquivalence_hoPullback_lift_discrete_iff_existsUnique (a : A → B)
    (b : A → C) (f : B → D) (g : C → D) :
    (∃ w : discrete.map (↾a) ≫ discrete.map (↾f) = discrete.map (↾b) ≫ discrete.map (↾g),
        IsWeakEquivalence (hoPullback.lift w)) ↔
      (∀ x, f (a x) = g (b x)) ∧ ∀ y z, f y = g z → ∃! x, a x = y ∧ b x = z := by
  rw [exists_isWeakEquivalence_hoPullback_lift_discrete_iff, Types.isPullback_iff]
  constructor
  · rintro ⟨w, h₁, h₂⟩
    refine ⟨fun x => congrArg (fun φ : A ⟶ D => φ x) w, fun y z hyz => ?_⟩
    obtain ⟨x, hx⟩ := h₂ y z hyz
    exact ⟨x, hx, fun x' hx' => h₁ x' x ⟨hx'.1.trans hx.1.symm, hx'.2.trans hx.2.symm⟩⟩
  · rintro ⟨w, h⟩
    refine ⟨by ext x; exact w x, fun x₁ y₁ hxy => ?_, fun y z hyz => ?_⟩
    · obtain ⟨x, -, hx⟩ := h (a x₁) (b x₁) (w x₁)
      exact (hx x₁ ⟨rfl, rfl⟩).trans (hx y₁ ⟨hxy.1.symm, hxy.2.symm⟩).symm
    · obtain ⟨x, hx, -⟩ := h y z hyz
      exact ⟨x, hx⟩

end

end HigherCat
