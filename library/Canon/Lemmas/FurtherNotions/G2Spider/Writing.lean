/-
Monoidal functors on webs that are written by other webs.
-/
import Canon.Lemmas.WebCategory.StrandRealization

/-!
# Functors on webs written by other webs

Suppose that the webs of a signature `T` are written by combinations of webs of a signature `S`,
every strand by several strands, and that the representation of a strand of `T` is a direct summand
of the tensor product along these strands.  A realization of the webs of `S` by representations then
gives a linear monoidal functor on the webs of `T`.

* `FurtherNotions.WrittenWebs.Writing`: the substitution with the direct summands.
* `FurtherNotions.WrittenWebs.Writing.coord`: the coordinates of a tensor product along a word.
* `FurtherNotions.WrittenWebs.Writing.functor`: the functor, with its monoidal and linear structures.
-/

universe u v w

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct

namespace FurtherNotions.WrittenWebs

open Skein PlanarWebSignature StrandRealization

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Bialgebra K A] {S : PlanarWebSignature}
  {Λ : Type w} {M : StrandModel K (Piece.dom (S := S)) (Piece.cod (S := S)) Λ}

/-- Webs of `T` written by combinations of webs of `S`, and direct summands of tensor products for
the strands of `T`. -/
structure Writing (R : StrandRealization M A) (T : PlanarWebSignature) where
  /-- The strands that stand for a strand. -/
  word : T.Colour → List S.Colour
  /-- The combinations of webs that stand for webs. -/
  sub : T.Diagram K →ₐ[K] S.Diagram K
  /-- Strands beside a web are written on their own. -/
  sub_whisk : ∀ x y m, sub (whisk K x y m) = whisk K (x.flatMap word) (y.flatMap word) (sub m)
  /-- The representation of a strand. -/
  obj : T.Colour → Hopf.FDRep K A
  /-- Its inclusion. -/
  incl : ∀ c, obj c ⟶ tensorWord R.obj (word c)
  /-- Its projection. -/
  proj : ∀ c, tensorWord R.obj (word c) ⟶ obj c
  /-- It is a direct summand. -/
  incl_proj : ∀ c, incl c ≫ proj c = 𝟙 _

namespace Writing

variable {R : StrandRealization M A} {T : PlanarWebSignature} (W : Writing R T)

/-- The inclusion along a word. -/
noncomputable def inclWord : ∀ x : List T.Colour,
    tensorWord W.obj x ⟶ tensorWord R.obj (x.flatMap W.word)
  | [] => 𝟙 _
  | c :: x => (W.incl c ⊗ₘ inclWord x) ≫
      (tensorWordAppend R.obj (W.word c) (x.flatMap W.word)).hom

/-- The projection along a word. -/
noncomputable def projWord : ∀ x : List T.Colour,
    tensorWord R.obj (x.flatMap W.word) ⟶ tensorWord W.obj x
  | [] => 𝟙 _
  | c :: x => (tensorWordAppend R.obj (W.word c) (x.flatMap W.word)).inv ≫
      (W.proj c ⊗ₘ projWord x)

/-- The tensor product along a word is a direct summand. -/
theorem inclWord_projWord : ∀ x, W.inclWord x ≫ W.projWord x = 𝟙 _
  | [] => Category.id_comp _
  | c :: x => by
    have h : (W.incl c ⊗ₘ W.inclWord x) ≫ (W.proj c ⊗ₘ W.projWord x) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, W.incl_proj, inclWord_projWord x, id_tensorHom_id]
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (tensorWordAppend R.obj _ _) _)).trans h)

/-- The coordinates of the tensor product along a word. -/
noncomputable def coord (x : List T.Colour) : (tensorWord W.obj x).V →ₗ[K] (List Λ →₀ K) :=
  R.wordCoord (x.flatMap W.word) ∘ₗ (W.inclWord x).1

/-- The coordinates determine a vector. -/
theorem coord_injective (x : List T.Colour) : Function.Injective (W.coord x) :=
  (R.wordCoord_injective _).comp <| Function.LeftInverse.injective (g := (W.projWord x).1)
    fun a => LinearMap.congr_fun (congrArg Subtype.val (W.inclWord_projWord x)) a

/-- The coordinates are combinations of states. -/
theorem coord_mem (x : List T.Colour) (a : (tensorWord W.obj x).V) :
    W.coord x a ∈ Finsupp.supported K K (M.states (x.flatMap W.word)) :=
  R.wordCoord_mem _ _

/-- The coordinates of a product of a vector of the first strand and one of the others. -/
theorem coord_cons (c : T.Colour) (x : List T.Colour) (a : (W.obj c).V)
    (b : (tensorWord W.obj x).V) : W.coord (c :: x) (a ⊗ₜ[K] b) =
      catLists K Λ (R.wordCoord (W.word c) ((W.incl c).1 a) ⊗ₜ[K] W.coord x b) :=
  R.wordCoord_append (W.word c) (x.flatMap W.word) ((W.incl c).1 a) ((W.inclWord x).1 b)

/-- The coordinates of a product along two words. -/
theorem coord_append : ∀ (x y : List T.Colour) (a : (tensorWord W.obj x).V)
    (b : (tensorWord W.obj y).V),
    W.coord (x ++ y) ((tensorWordAppend W.obj x y).hom.1 (a ⊗ₜ[K] b)) =
      catLists K Λ (W.coord x a ⊗ₜ[K] W.coord y b)
  | [], y, (a : K), b => by
    change W.coord y (a • b) = catLists K Λ (Finsupp.single [] a ⊗ₜ[K] _)
    rw [map_smul, catLists_nil_left]
  | c :: x, y, a, b => by
    suffices h : W.coord (c :: (x ++ y)) ∘ₗ (tensorWordAppend W.obj (c :: x) y).hom.1 =
        catLists K Λ ∘ₗ TensorProduct.map (W.coord (c :: x)) (W.coord y) from
      LinearMap.congr_fun h (a ⊗ₜ[K] b)
    refine TensorProduct.ext_threefold fun u t b => ?_
    refine (W.coord_cons c (x ++ y) u ((tensorWordAppend W.obj x y).hom.1 (t ⊗ₜ[K] b))).trans ?_
    rw [coord_append x y t b, ← catLists_assoc, ← W.coord_cons]
    rfl

/-- Strands on the right of a combination of webs do not take part. -/
theorem stateOp_catLists_right (r : List S.Colour) (n : S.Diagram K) (u : List Λ →₀ K)
    {w : List Λ →₀ K} (hw : w ∈ Finsupp.supported K K (M.states r)) :
    stateOp M.loc (whisk K [] r n) (catLists K Λ (u ⊗ₜ[K] w)) =
      catLists K Λ (stateOp M.loc n u ⊗ₜ[K] w) := by
  refine map_eq_of_forall_single
    (stateOp M.loc (whisk K [] r n) ∘ₗ catLists K Λ ∘ₗ TensorProduct.mk K _ _ u)
    (catLists K Λ ∘ₗ TensorProduct.mk K _ _ (stateOp M.loc n u)) (fun s hs => ?_) hw
  have e : ∀ u : List Λ →₀ K, catLists K Λ (u ⊗ₜ[K] Finsupp.single s 1) = embed K [] s u :=
    fun u => by rw [← catLists_single_eq_embed, catLists_nil_left, one_smul]
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, e]
  exact LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc [] r rfl (M.length_eq hs) n) u

/-- Strands on the left of a combination of webs do not take part. -/
theorem stateOp_catLists_left (l : List S.Colour) (n : S.Diagram K) {u : List Λ →₀ K}
    (hu : u ∈ Finsupp.supported K K (M.states l)) (w : List Λ →₀ K) :
    stateOp M.loc (whisk K l [] n) (catLists K Λ (u ⊗ₜ[K] w)) =
      catLists K Λ (u ⊗ₜ[K] stateOp M.loc n w) := by
  refine map_eq_of_forall_single
    (stateOp M.loc (whisk K l [] n) ∘ₗ catLists K Λ ∘ₗ (TensorProduct.mk K _ _).flip w)
    (catLists K Λ ∘ₗ (TensorProduct.mk K _ _).flip (stateOp M.loc n w)) (fun s hs => ?_) hu
  have e : ∀ u : List Λ →₀ K, catLists K Λ (Finsupp.single s 1 ⊗ₜ[K] u) = embed K s [] u :=
    fun u => by rw [← catLists_single_eq_embed, catLists_nil_right, one_smul]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, e]
  exact LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc l [] (M.length_eq hs) rfl n) w

/-- In coordinates the morphism `φ` is the operator of the combination that stands for `m`. -/
def Realizes {x y : List T.Colour} (m : T.Diagram K)
    (φ : tensorWord W.obj x ⟶ tensorWord W.obj y) : Prop :=
  ∀ a, W.coord y (φ.1 a) = stateOp M.loc (W.sub m) (W.coord x a)

variable {W}

/-- A realizing morphism is unique. -/
theorem Realizes.unique {x y : List T.Colour} {m : T.Diagram K}
    {φ ψ : tensorWord W.obj x ⟶ tensorWord W.obj y} (h : W.Realizes m φ) (h' : W.Realizes m ψ) :
    φ = ψ :=
  Hopf.FDRep.hom_ext (LinearMap.ext fun a => W.coord_injective y ((h a).trans (h' a).symm))

/-- The identity realizes the empty web. -/
theorem realizes_id (x : List T.Colour) : W.Realizes 1 (𝟙 (tensorWord W.obj x)) := fun a => by
  rw [map_one, stateOp_one]
  rfl

/-- Composites realize products, the lower factor first. -/
theorem Realizes.comp {x y z : List T.Colour} {m m' : T.Diagram K}
    {φ : tensorWord W.obj x ⟶ tensorWord W.obj y} {ψ : tensorWord W.obj y ⟶ tensorWord W.obj z}
    (h : W.Realizes m φ) (h' : W.Realizes m' ψ) : W.Realizes (m * m') (φ ≫ ψ) := fun a => by
  rw [map_mul, stateOp_mul, LinearMap.comp_apply, ← h a, ← h']
  rfl

/-- Sums realize sums. -/
theorem Realizes.add {x y : List T.Colour} {m m' : T.Diagram K}
    {φ ψ : tensorWord W.obj x ⟶ tensorWord W.obj y} (h : W.Realizes m φ) (h' : W.Realizes m' ψ) :
    W.Realizes (m + m') (φ + ψ) := fun a => by
  rw [map_add, map_add, LinearMap.add_apply, ← h a, ← h' a, Hopf.FDRep.add_val,
    LinearMap.add_apply, map_add]

/-- Multiples realize multiples. -/
theorem Realizes.smul {x y : List T.Colour} {m : T.Diagram K}
    {φ : tensorWord W.obj x ⟶ tensorWord W.obj y} (h : W.Realizes m φ) (r : K) :
    W.Realizes (r • m) (r • φ) := fun a => by
  rw [map_smul, map_smul, LinearMap.smul_apply, ← h a, Hopf.FDRep.smul_val, LinearMap.smul_apply,
    map_smul]

/-- Strands on the right. -/
theorem Realizes.whiskerRight {x y z : List T.Colour} {m : T.Diagram K}
    {φ : tensorWord W.obj x ⟶ tensorWord W.obj y}
    {ψ : tensorWord W.obj (x ++ z) ⟶ tensorWord W.obj (y ++ z)} (h : W.Realizes m φ)
    (h' : W.Realizes (whisk K [] z m) ψ) :
    φ ▷ tensorWord W.obj z ≫ (tensorWordAppend W.obj y z).hom =
      (tensorWordAppend W.obj x z).hom ≫ ψ := by
  refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun a b => W.coord_injective _ ?_)
  refine (W.coord_append y z (φ.1 a) b).trans (Eq.trans ?_ (h' _).symm)
  rw [W.sub_whisk, W.coord_append, h a]
  exact (stateOp_catLists_right _ _ _ (W.coord_mem z b)).symm

/-- Strands on the left. -/
theorem Realizes.whiskerLeft {x y z : List T.Colour} {m : T.Diagram K}
    {φ : tensorWord W.obj x ⟶ tensorWord W.obj y}
    {ψ : tensorWord W.obj (z ++ x) ⟶ tensorWord W.obj (z ++ y)} (h : W.Realizes m φ)
    (h' : W.Realizes (whisk K z [] m) ψ) :
    tensorWord W.obj z ◁ φ ≫ (tensorWordAppend W.obj z y).hom =
      (tensorWordAppend W.obj z x).hom ≫ ψ := by
  refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun a b => W.coord_injective _ ?_)
  refine (W.coord_append z y a (φ.1 b)).trans (Eq.trans ?_ (h' _).symm)
  rw [W.sub_whisk, W.coord_append, h b]
  exact (stateOp_catLists_left _ _ (W.coord_mem z a) _).symm

variable (W) {rel : T.Relations K}
  (hmap : ∀ {x y : List T.Colour} {m : T.Diagram K}, m ∈ webSpan K x y →
    ∃ φ : tensorWord W.obj x ⟶ tensorWord W.obj y, W.Realizes m φ)
  (hrel : ∀ {x y : List T.Colour} {m : T.Diagram K},
    m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations rel) () x y →
    ∀ a, stateOp M.loc (W.sub m) (W.coord x a) = 0)

include hmap hrel in
/-- Every morphism of webs is realized by all its representatives. -/
theorem exists_realizes_hom {X Y : PlanarWebCategory T rel} (f : X ⟶ Y) :
    ∃ φ : tensorWord W.obj X.word ⟶ tensorWord W.obj Y.word,
      ∀ m (hm : m ∈ webSpan K X.word Y.word),
        PlanarWebCategory.homMk (s := X) (t := Y) m hm = f → W.Realizes m φ := by
  obtain ⟨m₀, hm₀, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨φ, hφ⟩ := hmap hm₀
  refine ⟨φ, fun m hm e a => (hφ a).trans (Eq.symm ?_)⟩
  have h := hrel (Hom₂.mk_eq_mk_iff.1 e) a
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h

/-- The functor on the written webs. -/
noncomputable def functor : PlanarWebCategory T rel ⥤ Hopf.FDRep K A where
  obj X := tensorWord W.obj X.word
  map f := (W.exists_realizes_hom hmap hrel f).choose
  map_id X := ((W.exists_realizes_hom hmap hrel (𝟙 X)).choose_spec 1
    (one_mem_cells_of_eq () rfl) rfl).unique (realizes_id X.word)
  map_comp {X Y Z} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
    exact ((W.exists_realizes_hom hmap hrel _).choose_spec (m * m') (mul_mem_cells hm hm')
      rfl).unique (((W.exists_realizes_hom hmap hrel _).choose_spec m hm rfl).comp
        ((W.exists_realizes_hom hmap hrel _).choose_spec m' hm' rfl))

/-- The functor takes a combination of webs to the morphism with its operator. -/
theorem realizes_map {X Y : PlanarWebCategory T rel} {m : T.Diagram K}
    (hm : m ∈ webSpan K X.word Y.word) : W.Realizes m
      ((W.functor hmap hrel).map (PlanarWebCategory.homMk (s := X) (t := Y) m hm)) :=
  (W.exists_realizes_hom hmap hrel _).choose_spec m hm rfl

/-- The functor takes the morphism of an equality of words to the empty web. -/
theorem realizes_map_eqToHom {X Y : PlanarWebCategory T rel} (h : X = Y) :
    W.Realizes 1 ((W.functor hmap hrel).map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact realizes_id X.word

/-- The functor respects sums. -/
theorem functor_additive : (W.functor hmap hrel).Additive where
  map_add {X Y f g} := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
    exact ((W.exists_realizes_hom hmap hrel _).choose_spec (m + m') (add_mem hm hm') rfl).unique
      ((W.realizes_map hmap hrel hm).add (W.realizes_map hmap hrel hm'))

/-- The functor is linear. -/
theorem functor_linear : (W.functor hmap hrel).Linear K where
  map_smul {X Y} f r := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact ((W.exists_realizes_hom hmap hrel _).choose_spec (r • m) (Submodule.smul_mem _ r hm)
      rfl).unique ((W.realizes_map hmap hrel hm).smul r)

/-- The monoidal structure of the functor: concatenation of words. -/
noncomputable def functorCoreMonoidal : (W.functor hmap hrel).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := tensorWordAppend W.obj X.word Y.word
  μIso_hom_natural_left {X Y} f Z := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact (W.realizes_map hmap hrel hm).whiskerRight
      ((W.exists_realizes_hom hmap hrel _).choose_spec _
        (whisk_right_mem_cells Z.word rfl hm) rfl)
  μIso_hom_natural_right {Y Y'} X f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact (W.realizes_map hmap hrel hm).whiskerLeft
      ((W.exists_realizes_hom hmap hrel _).choose_spec _ (whisk_left_mem_cells X.word hm) rfl)
  associativity X Y Z := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext_threefold fun a b c => W.coord_injective _ ?_)
    refine (W.realizes_map_eqToHom hmap hrel
      (congrArg PlanarWebCategory.mk (List.append_assoc X.word Y.word Z.word)) _).trans ?_
    rw [map_one, stateOp_one, LinearMap.id_apply]
    refine (W.coord_append _ _ _ _).trans ?_
    refine (congrArg (fun w => catLists K Λ (w ⊗ₜ[K] _)) (W.coord_append _ _ _ _)).trans ?_
    refine (catLists_assoc _ _ _).trans (Eq.symm ?_)
    exact (W.coord_append _ _ _ _).trans
      (congrArg (fun w => catLists K Λ (_ ⊗ₜ[K] w)) (W.coord_append _ _ _ _))
  left_unitality X := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun (a : K) b =>
      W.coord_injective _ (Eq.symm ?_))
    refine (W.realizes_map_eqToHom hmap hrel
      (congrArg PlanarWebCategory.mk (List.nil_append X.word)) _).trans ?_
    rw [map_one, stateOp_one, LinearMap.id_apply]
    exact ((W.coord_append [] X.word a b).trans (catLists_nil_left a _)).trans
      ((W.coord X.word).map_smul a b).symm
  right_unitality X := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun b (a : K) =>
      W.coord_injective _ (Eq.symm ?_))
    refine (W.realizes_map_eqToHom hmap hrel
      (congrArg PlanarWebCategory.mk (List.append_nil X.word)) _).trans ?_
    rw [map_one, stateOp_one, LinearMap.id_apply]
    exact ((W.coord_append X.word [] b a).trans (catLists_nil_right a _)).trans
      ((W.coord X.word).map_smul a b).symm

/-- The functor is monoidal. -/
@[reducible]
noncomputable def functorMonoidal : (W.functor hmap hrel).Monoidal :=
  (W.functorCoreMonoidal hmap hrel).toMonoidal

end Writing

end FurtherNotions.WrittenWebs
