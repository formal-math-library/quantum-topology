import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityTwo.DiscreteBase
import Canon.Lemmas.InfinityTwo.SigmaPower

/-!
# The suspension of a quasicategory

The suspension of a quasicategory `X` is the `(∞,2)`-category with two objects `0` and `1` in which
the arrows from `0` to `1` form `X`, an object has no arrow to itself but its identity, and there is
no arrow from `1` to `0`.

## Main definitions and results

* `AdditionalLemmas.suspension`: the suspension as a simplicial object.
* `AdditionalLemmas.isInfinityTwoCategory_suspension`: it is an `(∞,2)`-category.
* `AdditionalLemmas.suspension.exists_isIso_homCategory` and
  `AdditionalLemmas.suspension.isEmpty_homCategory`: its categories of arrows.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat HigherCat SimplicialObject

namespace AdditionalLemmas

namespace suspension

/-- A monotone map to `{0, 1}` *jumps* when it takes both values. -/
def Jumps {n : SimplexCategory} (f : n ⟶ ⦋1⦌) : Prop :=
  ∃ i j, f.toOrderHom i ≠ f.toOrderHom j

/-- A map that jumps begins at `0` and ends at `1`. -/
theorem Jumps.ends {n : SimplexCategory} {f : n ⟶ ⦋1⦌} (h : Jumps f) :
    f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = 1 := by
  obtain ⟨i, j, h⟩ := h
  have h₀ := f.toOrderHom.monotone (Fin.zero_le i)
  have h₁ := f.toOrderHom.monotone (Fin.zero_le j)
  have h₂ := f.toOrderHom.monotone (Fin.le_last i)
  have h₃ := f.toOrderHom.monotone (Fin.le_last j)
  generalize f.toOrderHom i = a at *
  generalize f.toOrderHom j = b at *
  generalize f.toOrderHom 0 = c at *
  generalize f.toOrderHom (Fin.last _) = d at *
  revert a b c d
  decide

/-- If the restriction of a map jumps, so does the map. -/
theorem Jumps.of_comp {m n : SimplexCategory} {θ : m ⟶ n} {f : n ⟶ ⦋1⦌} (h : Jumps (θ ≫ f)) :
    Jumps f :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h⟩

/-- A map from a point does not jump. -/
theorem not_jumps_zero (f : ⦋0⦌ ⟶ ⦋1⦌) : ¬ Jumps f :=
  fun ⟨i, j, h⟩ => h (congrArg f.toOrderHom (Subsingleton.elim (α := Fin 1) i j))

/-! ### Gluing maps to `{0, 1}` -/

section Glue

variable (n₁ n₂ : ℕ)

/-- The inclusion of the first `n₁` steps. -/
abbrev front : ⦋n₁⦌ ⟶ ⦋n₁ + n₂⦌ :=
  SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
    Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))

/-- The inclusion of the last `n₂` steps. -/
abbrev back : ⦋n₂⦌ ⟶ ⦋n₁ + n₂⦌ :=
  SimplexCategory.mkHom (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
    Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))

variable {n₁ n₂}

/-- The first and the last steps cover the string. -/
theorem exists_front_or_back (i : Fin (n₁ + n₂ + 1)) :
    (∃ j, (front n₁ n₂).toOrderHom j = i) ∨ ∃ j, (back n₁ n₂).toOrderHom j = i := by
  by_cases h : (i : ℕ) ≤ n₁
  · exact .inl ⟨⟨i, Nat.lt_succ_of_le h⟩, rfl⟩
  · exact .inr ⟨⟨i - n₁, show i - n₁ < n₂ + 1 by omega⟩,
      Fin.ext (show n₁ + (i - n₁) = (i : ℕ) by omega)⟩

/-- A map is determined by its two restrictions. -/
theorem hom_ext_front_back {k k' : ⦋n₁ + n₂⦌ ⟶ ⦋1⦌} (h : front n₁ n₂ ≫ k = front n₁ n₂ ≫ k')
    (h' : back n₁ n₂ ≫ k = back n₁ n₂ ≫ k') : k = k' := by
  ext i : 3
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_front_or_back i
  · exact congrArg (fun f : ⦋n₁⦌ ⟶ ⦋1⦌ => f.toOrderHom j) h
  · exact congrArg (fun f : ⦋n₂⦌ ⟶ ⦋1⦌ => f.toOrderHom j) h'

/-- Two maps that fit together glue. -/
theorem exists_glue (f : ⦋n₁⦌ ⟶ ⦋1⦌) (g : ⦋n₂⦌ ⟶ ⦋1⦌)
    (h : f.toOrderHom (Fin.last n₁) = g.toOrderHom 0) :
    ∃ k : ⦋n₁ + n₂⦌ ⟶ ⦋1⦌, front n₁ n₂ ≫ k = f ∧ back n₁ n₂ ≫ k = g := by
  let F : Fin (n₁ + 1) →o Fin 2 := f.toOrderHom
  let G : Fin (n₂ + 1) →o Fin 2 := g.toOrderHom
  have h' : F (Fin.last n₁) = G 0 := h
  let K : Fin (n₁ + n₂ + 1) → Fin 2 := fun i =>
    if hi : (i : ℕ) ≤ n₁ then F ⟨i, by omega⟩ else G ⟨i - n₁, by omega⟩
  have hK : Monotone K := fun i j hij => by
    rw [Fin.le_def] at hij
    by_cases hi : (i : ℕ) ≤ n₁ <;> by_cases hj : (j : ℕ) ≤ n₁ <;>
      simp only [K, hi, hj, dite_true, dite_false]
    · exact F.monotone hij
    · exact (F.monotone (Fin.le_last _)).trans (h'.le.trans (G.monotone (Fin.zero_le _)))
    · omega
    · exact G.monotone (Nat.sub_le_sub_right hij n₁)
  refine ⟨SimplexCategory.mkHom ⟨K, hK⟩, ?_, ?_⟩
  · ext i : 3
    exact dif_pos (Nat.le_of_lt_succ i.2)
  · ext i : 3
    change K (Fin.natAdd n₁ i) = G i
    by_cases hi : (i : ℕ) = 0
    · obtain rfl : i = 0 := Fin.ext hi
      exact (dif_pos le_rfl).trans h'
    · refine (dif_neg (by rw [Fin.val_natAdd]; omega)).trans (congrArg G (Fin.ext ?_))
      exact Nat.add_sub_cancel_left _ _

/-- A map that jumps does so among the first or among the last steps. -/
theorem Jumps.front_or_back {k : ⦋n₁ + n₂⦌ ⟶ ⦋1⦌} (h : Jumps k) :
    Jumps (front n₁ n₂ ≫ k) ∨ Jumps (back n₁ n₂ ≫ k) := by
  by_contra! H
  obtain ⟨i, j, hij⟩ := h
  have key (i) : k.toOrderHom i = k.toOrderHom ((back n₁ n₂).toOrderHom 0) := by
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_front_or_back i
    · by_contra h
      exact H.1 ⟨j, Fin.last n₁, h⟩
    · by_contra h
      exact H.2 ⟨j, 0, h⟩
  exact hij ((key i).trans (key j).symm)

/-- A map jumps at most once. -/
theorem Jumps.not_back {k : ⦋n₁ + n₂⦌ ⟶ ⦋1⦌} (h : Jumps (front n₁ n₂ ≫ k)) :
    ¬ Jumps (back n₁ n₂ ≫ k) :=
  fun h' => absurd (h.ends.2.symm.trans h'.ends.1) (by decide)

end Glue

end suspension

open suspension

/-- The suspension of a simplicial set `X`: two objects `0` and `1`, with `X` as the arrows from `0`
to `1` and no others but identities. A string of `n` arrows is a monotone map from `[n]` to the
objects, with a simplex of `X` when both objects occur. -/
def suspension (X : SSet.{0}) : SimplicialObject SSet.{0} where
  obj n := sigmaSSet fun f : n.unop ⟶ ⦋1⦌ => propPower (Jumps f) X
  map θ :=
    { app := fun U => ↾fun z => ⟨θ.unop ≫ z.1, fun h => z.2 h.of_comp⟩
      naturality := fun _ _ _ => rfl }
  map_id _ := by
    ext U z
    exact sigma_propPower_ext (Category.id_comp _) fun _ _ => rfl
  map_comp _ _ := by
    ext U z
    exact sigma_propPower_ext (Category.assoc _ _ _) fun _ _ => rfl

namespace suspension

variable {X : SSet.{0}}

/-- Strings of length `0` are equal when they are at the same object. -/
theorem ext_zero {U : SimplexCategoryᵒᵖ} {x y : ((suspension X) _⦋0⦌).obj U} (h : x.1 = y.1) :
    x = y :=
  sigma_propPower_ext h fun a => (not_jumps_zero _ a).elim

/-- The objects on a string. -/
def shape (X : SSet.{0}) (n : SimplexCategoryᵒᵖ) :
    (suspension X).obj n ⟶ discrete.obj (n.unop ⟶ ⦋1⦌) :=
  sigmaDesc fun f => { app := fun _ => ↾fun _ => f, naturality := fun _ _ _ => rfl }

/-- The space of objects is discrete. -/
instance isIso_shape : IsIso (shape X (op ⦋0⦌)) := by
  have : ∀ U, IsIso ((shape X (op ⦋0⦌)).app U) := fun U => by
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ h => ext_zero h, fun f => ⟨⟨f, fun a => (not_jumps_zero f a).elim⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The Segal condition. -/
theorem segal (n₁ n₂ : ℕ) :
    ∃ s : (suspension X) _⦋n₁ + n₂⦌ ⟶ comma
        ((suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
          ((suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op),
      s ≫ comma.toProd _ _ =
        lift ((suspension X).map (front n₁ n₂).op) ((suspension X).map (back n₁ n₂).op) ∧
      s ≫ comma.toArrow _ _ = (suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫ ((suspension X) _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _ ∧
      IsCategoricalEquivalence s := by
  have ha : (suspension X).map (front n₁ n₂).op ≫
      (suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op =
        (suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
          (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op := by
    rw [← Functor.map_comp, ← op_comp]
    rfl
  have hb : (suspension X).map (back n₁ n₂).op ≫
      (suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op =
        (suspension X).map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
          (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op := by
    rw [← Functor.map_comp, ← op_comp]
    rfl
  obtain ⟨s, hs, hs', _⟩ := exists_isIso_comma_lift (shape X (op ⦋0⦌)) _ _ _ _ _ ha hb
    (fun U x y h h' => by
      refine sigma_propPower_ext (hom_ext_front_back (congrArg Sigma.fst h)
        (congrArg Sigma.fst h')) fun a b => ?_
      obtain ha | ha := a.front_or_back
      · exact snd_eq_of_eq h ha (congrArg Sigma.fst h ▸ ha)
      · exact snd_eq_of_eq h' ha (congrArg Sigma.fst h' ▸ ha))
    (fun U x y h => by
      classical
      obtain ⟨f, x⟩ := x
      obtain ⟨g, y⟩ := y
      obtain ⟨k, rfl, rfl⟩ := exists_glue f g
        (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) (congrArg Sigma.fst h))
      exact ⟨⟨k, fun hk => if hf : Jumps (front n₁ n₂ ≫ k) then x hf else
          y (hk.front_or_back.resolve_left hf)⟩,
        sigma_propPower_ext rfl fun a _ => dif_pos a,
        sigma_propPower_ext rfl fun a _ => dif_neg fun h => h.not_back a⟩)
  exact ⟨s, hs, hs', fun A => isEquivalence_hoEHomMap_of_isIso s A⟩

/-- An invertible arrow begins and ends at the same object. -/
theorem not_jumps_of_isInvertiblePoint {α : ((suspension X) _⦋1⦌) _⦋0⦌}
    (h : (suspension X).IsInvertiblePoint α) : ¬ Jumps α.1 := by
  obtain ⟨β, σ, τ, x, y, h₁, -, h₃, -⟩ := h
  have h₁' : SimplexCategory.δ 2 ≫ σ.1 = α.1 := app_eq_of_vertexIso (shape X _) h₁
  have h₃' : SimplexCategory.δ 1 ≫ σ.1 = SimplexCategory.σ 0 ≫ x.1 :=
    app_eq_of_vertexIso (shape X _) h₃
  rw [← h₁']
  intro h
  have h₀ : σ.1.toOrderHom (0 : Fin 3) = 0 := h.ends.1
  have h₁ : σ.1.toOrderHom (1 : Fin 3) = 1 := h.ends.2
  have h₂ : σ.1.toOrderHom (0 : Fin 3) = σ.1.toOrderHom (2 : Fin 3) :=
    (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) h₃').trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 1) h₃').symm
  have h₃ := σ.1.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [← h₂, h₀, h₁] at h₃
  exact absurd h₃ (by decide)

/-- Identities are invertible. -/
theorem isInvertiblePoint_σ (x : ((suspension X) _⦋0⦌) _⦋0⦌) :
    (suspension X).IsInvertiblePoint (((suspension X).σ 0).app _ x) := by
  have h (i : Fin 3) : ((suspension X) _⦋1⦌).VertexIso (((suspension X).δ i).app _
      (((suspension X).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ x))
        (((suspension X).σ 0).app _ x) := by
    have e : (suspension X).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op ≫ (suspension X).δ i =
        (suspension X).σ 0 := by
      rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun θ => (suspension X).map (Quiver.Hom.op θ))
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact ⟨eqToIso (congrArg _ (congrArg (fun f => f.app (op ⦋0⦌) x) e))⟩
  exact ⟨_, _, _, x, x, h 2, h 0, h 1, h 2, h 0, h 1⟩

variable (X) in
/-- The completeness condition. -/
theorem complete :
    ∃ g : (suspension X) _⦋0⦌ ⟶ (suspension X).invertibleOneMorphisms.toSSet,
      g ≫ (suspension X).invertibleOneMorphisms.ι = (suspension X).σ 0 ∧
        IsCategoricalEquivalence g := by
  have hmem (U) (x : ((suspension X) _⦋0⦌).obj U) :
      ((suspension X).σ 0).app U x ∈ (suspension X).invertibleOneMorphisms.obj U := by
    intro f
    have h : ((suspension X) _⦋1⦌).map f.op (((suspension X).σ 0).app U x) =
        ((suspension X) _⦋1⦌).σ 0 (((suspension X).σ 0).app _
          (((suspension X) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ U.unop 0).op x)) :=
      sigma_propPower_ext rfl fun a => (not_jumps_zero _ a.of_comp).elim
    rw [h]
    refine ⟨?_, ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
    exact (congrArg (suspension X).IsInvertiblePoint
      (SSet.δ_comp_σ_succ_apply (0 : Fin 1) _)).mpr (isInvertiblePoint_σ _)
  let g : (suspension X) _⦋0⦌ ⟶ (suspension X).invertibleOneMorphisms.toSSet :=
    Subcomplex.lift ((suspension X).σ 0) (by rintro U _ ⟨x, rfl⟩; exact hmem U x)
  have : ∀ U, IsIso (g.app U) := fun U => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y h => ext_zero ?_, fun z => ?_⟩
    · ext i : 3
      fin_cases i
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 0)
        (congrArg Sigma.fst (congrArg Subtype.val h))
    · have hz : ¬ Jumps z.1.1 :=
        not_jumps_of_isInvertiblePoint (z.2 (SimplexCategory.const ⦋1⦌ U.unop 0)).1
      refine ⟨((suspension X).δ 0).app U z.1, Subtype.ext
        (sigma_propPower_ext ?_ fun _ a => (hz a).elim)⟩
      ext i : 3
      by_contra h
      exact hz ⟨_, _, h⟩
  have : IsIso g := NatIso.isIso_of_isIso_app _
  exact ⟨g, Subcomplex.lift_ι _ _, fun A => isEquivalence_hoEHomMap_of_isIso g A⟩

end suspension

/-- The suspension of a quasicategory is an `(∞,2)`-category. -/
theorem isInfinityTwoCategory_suspension (X : SSet.{0}) [X.Quasicategory] :
    (suspension X).IsInfinityTwoCategory where
  quasicategory _ := quasicategory_sigmaSSet fun _ => quasicategory_propPower _ X
  kanComplex_zero :=
    have := discrete_kanComplex (⦋0⦌ ⟶ ⦋1⦌)
    kanComplex_of_isIso (shape X (op ⦋0⦌))
  segal := segal
  complete := complete X

/-! ### Categories of arrows -/

namespace suspension

variable {X : SSet.{0}}

/-- The pair of objects at two points. -/
def pair (X : SSet.{0}) : (suspension X) _⦋0⦌ ⊗ (suspension X) _⦋0⦌ ⟶
    discrete.obj ((⦋0⦌ ⟶ ⦋1⦌) × (⦋0⦌ ⟶ ⦋1⦌)) where
  app _ := ↾fun z => (z.1.1, z.2.1)
  naturality _ _ _ := rfl

instance mono_pair : Mono (pair X) := by
  have : ∀ U, Mono ((pair X).app U) := fun U => (mono_iff_injective _).2 fun z z' h =>
    Prod.ext (ext_zero (congrArg Prod.fst h)) (ext_zero (congrArg Prod.snd h))
  exact NatTrans.mono_of_mono_app _

/-- The arrows from `0` to `1` form `X`, and those from an object to itself a point. -/
theorem exists_isIso_homCategory (f : ⦋1⦌ ⟶ ⦋1⦌) (x y : ((suspension X) _⦋0⦌) _⦋0⦌)
    (hx : x.1 = SimplexCategory.δ 1 ≫ f) (hy : y.1 = SimplexCategory.δ 0 ≫ f) :
    ∃ s : propPower (Jumps f) X ⟶ (suspension X).homCategory x y, IsIso s := by
  obtain ⟨s, -, -, hs⟩ := exists_isIso_comma_lift (pair X)
    (lift ((suspension X).δ 1) ((suspension X).δ 0))
    (lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))
    (stdSimplex.isTerminalObj₀.from _ ≫ lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))
    (sigmaInj _ f) (stdSimplex.isTerminalObj₀.from _)
    (by ext U z; exacts [ext_zero hx.symm, ext_zero hy.symm]) rfl
    (fun U z z' h _ => sigmaInj_app_injective _ _ h) (fun U z t h => by
      have h₁ : SimplexCategory.δ 1 ≫ z.1 = SimplexCategory.δ 1 ≫ f :=
        (congrArg (fun z => z.1.1) h).trans hx
      have h₀ : SimplexCategory.δ 0 ≫ z.1 = SimplexCategory.δ 0 ≫ f :=
        (congrArg (fun z => z.2.1) h).trans hy
      obtain ⟨g, w⟩ := z
      obtain rfl : g = f := by
        ext i : 3
        fin_cases i
        · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) h₁
        · exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) h₀
      exact ⟨w, rfl, (subsingleton_stdSimplex_zero U).elim _ _⟩)
  exact ⟨s, hs⟩

/-- The arrows from an object to itself form a quasicategory equivalent to the nerve of its homotopy
category. -/
theorem homCategory_self [X.Quasicategory] (x : ((suspension X) _⦋0⦌) _⦋0⦌) :
    ((suspension X).homCategory x x).Quasicategory ∧
      IsCategoricalEquivalence (nerveAdjunction.unit.app ((suspension X).homCategory x x)) := by
  obtain ⟨s, _⟩ := exists_isIso_homCategory (SimplexCategory.σ 0 ≫ x.1) x x
    (by ext i : 3; fin_cases i; rfl) (by ext i : 3; fin_cases i; rfl)
  have := quasicategory_propPower (Jumps (SimplexCategory.σ 0 ≫ x.1)) X
  exact ⟨quasicategory_of_iso (asIso s), isCategoricalEquivalence_unit_of_isIso s
    (isCategoricalEquivalence_unit_propPower_of_not fun h => not_jumps_zero _ h.of_comp)⟩

/-- There is no arrow from `1` to `0`. -/
theorem isEmpty_homCategory (x y : ((suspension X) _⦋0⦌) _⦋0⦌)
    (h : ¬ x.1.toOrderHom 0 ≤ y.1.toOrderHom 0) (U : SimplexCategoryᵒᵖ) :
    IsEmpty (((suspension X).homCategory x y).obj U) := by
  refine ⟨fun w => h ?_⟩
  have h' := congrArg (fun f => f.app U w) (toProd_fst_comp_eq (pair X)
    (lift ((suspension X).δ 1) ((suspension X).δ 0))
    (lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)))
  have hx : _ = x.1 := congrArg (fun z => z.1.1) h'
  have hy : _ = y.1 := congrArg (fun z => z.2.1) h'
  rw [← hx, ← hy]
  exact ((comma.toProd _ _).app U w).1.1.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)

/-- Every category of arrows is `X` or equivalent to the nerve of its homotopy category. -/
theorem homCategory_cases [X.Quasicategory] (x y : ((suspension X) _⦋0⦌) _⦋0⦌) :
    (∃ s : X ⟶ (suspension X).homCategory x y, IsIso s) ∨
      ((suspension X).homCategory x y).Quasicategory ∧
        IsCategoricalEquivalence (nerveAdjunction.unit.app ((suspension X).homCategory x y)) := by
  by_cases h : x.1.toOrderHom 0 ≤ y.1.toOrderHom 0
  · obtain ⟨s, _⟩ := exists_isIso_homCategory (SimplexCategory.mkOfLe _ _ h) x y
      (by ext i : 3; fin_cases i; rfl) (by ext i : 3; fin_cases i; rfl)
    by_cases hJ : Jumps (SimplexCategory.mkOfLe _ _ h)
    · obtain ⟨c, _⟩ := exists_isIso_propPower (X := X) hJ
      exact .inl ⟨c ≫ s, inferInstance⟩
    · have := quasicategory_propPower (Jumps (SimplexCategory.mkOfLe _ _ h)) X
      exact .inr ⟨quasicategory_of_iso (asIso s), isCategoricalEquivalence_unit_of_isIso s
        (isCategoricalEquivalence_unit_propPower_of_not hJ)⟩
  · have h' := isEmpty_homCategory x y h (op ⦋0⦌)
    have : ((suspension X).homCategory x y).Quasicategory :=
      ⟨fun n i σ _ _ => (h'.false (σ.app _ (horn.const n i 0 _))).elim⟩
    refine .inr ⟨this, isCategoricalEquivalence_unit_of_boundary fun n β =>
      (h'.false (β.app _ ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩)).elim⟩
    rw [boundary_obj_eq_univ 0 (n + 3) (by omega)]
    exact Set.mem_univ _

end suspension

end AdditionalLemmas
