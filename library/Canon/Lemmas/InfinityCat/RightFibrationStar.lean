/-
Lifts against right fibrations over a finite set of objects below a chain.
-/
import Canon.Lemmas.InfinityCat.RightFibrationDeformation
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Right fibrations over a set below a chain

Let `P` be a set `S` put below a chain `0 ≤ ⋯ ≤ m`.  Its nerve is the join of `S` and the
simplex `Δ[m]`, and `chainBoundary S m` is the join of `S` and the boundary.  If lifts of a map
to the base of a right fibration extend from `S` to its cone with tip `0`, with parameters in
any simplicial set relative to any simplicial subset, then they extend from the join with the
boundary to the whole nerve.

## Main results

* `InfinityCat.SetBelowChain.extendsOver`: the extension, by induction on the length of the
  chain.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The set `S` below the chain `0 ≤ ⋯ ≤ m`. -/
def SetBelowChain (S : Type u) (m : ℕ) : Type u :=
  S ⊕ ULift.{u} (Fin (m + 1))

namespace SetBelowChain

variable {S : Type u} {m k : ℕ}

/-- A member of the set. -/
def src (s : S) : SetBelowChain S m :=
  Sum.inl s

/-- A member of the chain. -/
def level (i : Fin (m + 1)) : SetBelowChain S m :=
  Sum.inr ⟨i⟩

instance : Preorder (SetBelowChain S m) where
  le
    | Sum.inl a, Sum.inl b => a = b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr i, Sum.inr j => i.down ≤ j.down
  le_refl
    | Sum.inl _ => rfl
    | Sum.inr i => le_refl i.down
  le_trans
    | Sum.inl _, Sum.inl _, Sum.inl _, h, h' => h.trans h'
    | Sum.inl _, _, Sum.inr _, _, _ => trivial
    | Sum.inr _, Sum.inr _, Sum.inr _, h, h' => le_trans (α := Fin (m + 1)) h h'
    | Sum.inl _, Sum.inr _, Sum.inl _, _, h => h.elim
    | Sum.inr _, Sum.inl _, _, h, _ => h.elim
    | Sum.inr _, Sum.inr _, Sum.inl _, _, h => h.elim

theorem src_le_level (s : S) (i : Fin (m + 1)) : src s ≤ level i :=
  trivial

theorem level_le_level {i j : Fin (m + 1)} (h : i ≤ j) :
    (level i : SetBelowChain S m) ≤ level j :=
  h

theorem level_inj {i j : Fin (m + 1)} :
    (level i : SetBelowChain S m) = level j ↔ i = j :=
  ⟨fun h => congrArg ULift.down (Sum.inr_injective h), fun h => congrArg level h⟩

theorem src_ne_level (s : S) (i : Fin (m + 1)) : src s ≠ level i :=
  Sum.inl_ne_inr

/-- A monotone map of the vertices as a map of nerves. -/
def mapNerve {P Q : Type u} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    nerve P ⟶ nerve Q :=
  nerveMap hf.functor

/-- A monotone motion of the vertices as a homotopy of the nerve. -/
def motion {P Q : Type u} [Preorder P] [Preorder Q] (f : P × Fin 2 → Q) (hf : Monotone f) :
    nerve P ⊗ Δ[1] ⟶ nerve Q where
  app _ := ↾fun x => Monotone.functor
    (f := fun j => f (x.1.obj j, (stdSimplex.objEquiv x.2).toOrderHom j))
    fun _ _ h => hf ⟨leOfHom (x.1.map (homOfLE h)), (stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩
  naturality _ _ _ := rfl

/-- Simplices of a nerve of a preorder are equal when their vertices are. -/
theorem nerve_ext {P : Type u} [Preorder P] {d : SimplexCategoryᵒᵖ} {x y : (nerve P).obj d}
    (h : ∀ j, x.obj j = y.obj j) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The simplices that avoid a member of the chain. -/
def chainBoundary (S : Type u) (m : ℕ) : (nerve (SetBelowChain S m)).Subcomplex where
  obj _ := {x | ∃ i : Fin (m + 1), ∀ j, x.obj j ≠ level i}
  map _ _ := fun ⟨i, hi⟩ => ⟨i, fun _ => hi _⟩

/-- The simplices that avoid a member of the chain other than the last. -/
def chainHorn (S : Type u) (m : ℕ) : (nerve (SetBelowChain S (m + 1))).Subcomplex where
  obj _ := {x | ∃ i : Fin (m + 1), ∀ j, x.obj j ≠ level i.castSucc}
  map _ _ := fun ⟨i, hi⟩ => ⟨i, fun _ => hi _⟩

theorem chainHorn_le (S : Type u) (m : ℕ) : chainHorn S m ≤ chainBoundary S (m + 1) :=
  fun _ _ ⟨i, hi⟩ => ⟨i.castSucc, hi⟩

/-- The inclusion of a chain into a longer one, at the bottom. -/
def face : SetBelowChain S m → SetBelowChain S (m + 1)
  | Sum.inl s => src s
  | Sum.inr i => level i.down.castSucc

theorem monotone_face : Monotone (face : SetBelowChain S m → _)
  | Sum.inl _, Sum.inl _, h => congrArg src h |>.le
  | Sum.inl _, Sum.inr _, _ => trivial
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, h => Fin.castSucc_le_castSucc_iff.2 h

/-- The inclusion of the tip `0` of the cone. -/
def bottom : SetBelowChain S 0 → SetBelowChain S m
  | Sum.inl s => src s
  | Sum.inr _ => level 0

theorem monotone_bottom : Monotone (bottom : SetBelowChain S 0 → SetBelowChain S m)
  | Sum.inl _, Sum.inl _, h => congrArg src h |>.le
  | Sum.inl _, Sum.inr _, _ => trivial
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, _ => le_refl (0 : Fin (m + 1))

/-- The last member of a chain sent to the one before. -/
def shorten : SetBelowChain S (m + 1) → SetBelowChain S m
  | Sum.inl s => src s
  | Sum.inr i => level ⟨min i.down.1 m, by omega⟩

theorem monotone_shorten : Monotone (shorten : SetBelowChain S (m + 1) → _)
  | Sum.inl _, Sum.inl _, h => congrArg src h |>.le
  | Sum.inl _, Sum.inr _, _ => trivial
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, h => Fin.mk_le_mk.2 (min_le_min_right m (Fin.le_def.1 h))

theorem shorten_face : ∀ p : SetBelowChain S m, shorten (face p) = p
  | Sum.inl _ => rfl
  | Sum.inr i => congrArg level (Fin.ext (min_eq_left (show i.down.1 ≤ m by have := i.down.2; omega)))

theorem face_shorten : ∀ p : SetBelowChain S (m + 1), p ≠ level (Fin.last (m + 1)) →
    face (shorten p) = p
  | Sum.inl _, _ => rfl
  | Sum.inr i, h => by
    refine congrArg level (Fin.ext ?_)
    change min i.down.1 m = i.down.1
    have h' : i.down.1 ≠ m + 1 := fun e => h (congrArg (Sum.inr ∘ ULift.up) (Fin.ext e))
    have := i.down.2
    omega

/-- The member before the last one moved to the last one at the time `1`. -/
def slide (q : SetBelowChain S (m + 1) × Fin 2) : SetBelowChain S (m + 1) :=
  match q.1 with
  | Sum.inl s => src s
  | Sum.inr i => if i.down = (Fin.last m).castSucc ∧ q.2 = 1 then level (Fin.last (m + 1))
      else level i.down

theorem monotone_slide : Monotone (slide : SetBelowChain S (m + 1) × Fin 2 → _) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ ⟨h, h'⟩
  match p, p', h with
  | Sum.inl s, Sum.inl s', h => exact (congrArg src h).le
  | Sum.inl s, Sum.inr i, _ =>
    dsimp only [slide]
    split_ifs <;> exact src_le_level _ _
  | Sum.inr i, Sum.inl s, h => exact h.elim
  | Sum.inr i, Sum.inr j, h =>
    have h₁ : i.down ≤ j.down := h
    dsimp only [slide]
    split_ifs with hi hj hj
    · exact le_refl _
    · refine level_le_level (Fin.le_def.2 ?_)
      have e : i.down.1 = m := congrArg Fin.val hi.1
      have h₂ : j.down.1 ≠ m := fun e' => hj ⟨Fin.ext e',
        le_antisymm (Fin.le_last _) (hi.2.symm.le.trans h')⟩
      have := Fin.le_def.1 h₁
      have := j.down.2
      change m + 1 ≤ j.down.1
      omega
    · exact level_le_level (Fin.le_last _)
    · exact level_le_level h₁

theorem slide_zero : ∀ p : SetBelowChain S (m + 1), slide (p, 0) = p
  | Sum.inl _ => rfl
  | Sum.inr _ => if_neg fun h => absurd h.2 (show ¬(0 : Fin 2) = 1 from by decide)

theorem slide_one_ne (p : SetBelowChain S (m + 1)) :
    slide (p, 1) ≠ level (Fin.last m).castSucc := by
  match p with
  | Sum.inl _ => exact src_ne_level _ _
  | Sum.inr i =>
    dsimp only [slide]
    split_ifs with h
    · exact fun e => (Fin.castSucc_lt_last (Fin.last m)).ne' (level_inj.1 e)
    · exact fun e => h ⟨level_inj.1 e, rfl⟩

theorem slide_ne {p : SetBelowChain S (m + 1)} {i : Fin (m + 1)} (t : Fin 2)
    (h : p ≠ level i.castSucc) : slide (p, t) ≠ level i.castSucc := by
  match p with
  | Sum.inl _ => exact src_ne_level _ _
  | Sum.inr j =>
    dsimp only [slide]
    split_ifs with hj
    · exact fun e => (Fin.castSucc_lt_last i).ne' (level_inj.1 e)
    · exact h

variable {X B : SSet.{u}}

/-- Lifts along `q` of the given map extend from the join with the boundary, relative to any
simplicial subset of any simplicial set of parameters. -/
def ExtendsOver (q : X ⟶ B) (φ : nerve (SetBelowChain S m) ⟶ B) : Prop :=
  ∀ (Z : SSet.{u}) (C : Z.Subcomplex) (a : ((chainBoundary S m).unionProd C : SSet.{u}) ⟶ X),
    a ≫ q = ((chainBoundary S m).unionProd C).ι ≫ fst _ _ ≫ φ →
      ∃ g : nerve (SetBelowChain S m) ⊗ Z ⟶ X, g ≫ q = fst _ _ ≫ φ ∧
        ((chainBoundary S m).unionProd C).ι ≫ g = a

/-- The forward deformation into the horn. -/
theorem exists_extension_chainHorn {q : X ⟶ B} (hq : IsRightFibration q) {Z : SSet.{u}}
    (C : Z.Subcomplex) (π : nerve (SetBelowChain S (m + 1)) ⊗ Z ⟶ B)
    (a : ((chainHorn S m).unionProd C : SSet.{u}) ⟶ X)
    (ha : a ≫ q = ((chainHorn S m).unionProd C).ι ≫ π) :
    ∃ g : nerve (SetBelowChain S (m + 1)) ⊗ Z ⟶ X, g ≫ q = π ∧
      ((chainHorn S m).unionProd C).ι ≫ g = a := by
  refine exists_extension_of_push
    (lift ((fst _ _ ▷ Δ[1]) ≫ motion slide monotone_slide) (fst _ _ ≫ snd _ _))
    (fun d x t hx => ?_) hq ?_ (fun d x => ?_) ha
  · obtain ⟨x, z⟩ := x
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact Or.inl hz
    · exact Or.inr ⟨i, fun j => slide_ne _ (hi j)⟩
  · apply NatTrans.ext
    funext d
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext (nerve_ext fun j => ?_) rfl
    exact slide_zero (S := S) (m := m) _
  · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨Fin.last m, fun j => slide_one_ne _⟩)

variable {Z : SSet.{u}} {C : Z.Subcomplex} {W : SSet.{u}}

/-- The simplices of parameters in `C` or at one of the ends of the interval. -/
def endsUnion (C : Z.Subcomplex) : (Z ⊗ Δ[1]).Subcomplex :=
  C.preimage (fst _ _) ⊔ (Subcomplex.range ι₀ ⊔ Subcomplex.range ι₁)

/-- A simplex of the interval is at the end `0`. -/
def IsZero {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) : Prop :=
  ∀ j, (stdSimplex.objEquiv t).toOrderHom j = 0

theorem isZero_of_mem_range_ι₀ {d : SimplexCategoryᵒᵖ} {z : (Z ⊗ Δ[1]).obj d}
    (h : z ∈ (Subcomplex.range ι₀ : (Z ⊗ Δ[1]).Subcomplex).obj d) : IsZero z.2 := by
  obtain ⟨w, rfl⟩ := h
  exact fun _ => rfl

theorem not_isZero_of_mem_range_ι₁ {d : SimplexCategoryᵒᵖ} {z : (Z ⊗ Δ[1]).obj d}
    (h : z ∈ (Subcomplex.range ι₁ : (Z ⊗ Δ[1]).Subcomplex).obj d) : ¬ IsZero z.2 := by
  obtain ⟨w, rfl⟩ := h
  exact fun h => absurd (h 0) (show (1 : Fin 2) ≠ 0 from by decide)

open Classical in
/-- Two maps on a product that agree on the union of two subsets give a map on the product with
the interval restricted to these subsets and the two ends. -/
theorem exists_endsMap {K : SSet.{u}} (D : K.Subcomplex) (f₀ f₁ : K ⊗ Z ⟶ W)
    (h : (D.unionProd C).ι ≫ f₀ = (D.unionProd C).ι ≫ f₁) :
    ∃ F : (D.unionProd (endsUnion C) : SSet.{u}) ⟶ W, ∀ (d : SimplexCategoryᵒᵖ)
      (w : (D.unionProd (endsUnion C) : SSet.{u}).obj d),
      F.app d w = if IsZero w.1.2.2 then f₀.app d (w.1.1, w.1.2.1)
        else f₁.app d (w.1.1, w.1.2.1) := by
  refine ⟨{ app := fun d => ↾fun w => if IsZero w.1.2.2 then f₀.app d (w.1.1, w.1.2.1)
              else f₁.app d (w.1.1, w.1.2.1),
            naturality := fun d d' θ => ?_ }, fun _ _ => rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun w => ?_
  obtain ⟨⟨x, z, t⟩, hw⟩ := w
  change (if IsZero ((Δ[1] : SSet.{u}).map θ t) then f₀.app d' (K.map θ x, Z.map θ z)
      else f₁.app d' (K.map θ x, Z.map θ z)) =
    W.map θ (if IsZero t then f₀.app d (x, z) else f₁.app d (x, z))
  have n₀ : f₀.app d' (K.map θ x, Z.map θ z) = W.map θ (f₀.app d (x, z)) :=
    NatTrans.naturality_apply f₀ θ ((x, z) : (K ⊗ Z).obj d)
  have n₁ : f₁.app d' (K.map θ x, Z.map θ z) = W.map θ (f₁.app d (x, z)) :=
    NatTrans.naturality_apply f₁ θ ((x, z) : (K ⊗ Z).obj d)
  by_cases ht : IsZero t
  · rw [if_pos ht, if_pos (show IsZero ((Δ[1] : SSet.{u}).map θ t) from fun j => ht _), n₀]
  rw [if_neg ht]
  by_cases ht' : IsZero ((Δ[1] : SSet.{u}).map θ t)
  · have hag : (x, z) ∈ (D.unionProd C).obj d := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      obtain (hz | hz | hz) | hx := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
      · exact Or.inl hz
      · exact absurd (isZero_of_mem_range_ι₀ hz) ht
      · refine absurd ht' ?_
        obtain ⟨z', hz'⟩ := hz
        have e : t = ((ι₁ (X := Z)).app d z').2 := (congrArg Prod.snd hz').symm
        subst e
        exact fun h => absurd (h 0) (show (1 : Fin 2) ≠ 0 from by decide)
      · exact Or.inr hx
    rw [if_pos ht', n₀]
    exact congrArg (W.map θ) (ConcreteCategory.congr_hom (congr_app h d) ⟨_, hag⟩)
  · rw [if_neg ht', n₁]

/-- A simplex avoids the last member of the chain. -/
def AvoidsLast {d : SimplexCategoryᵒᵖ} (x : (nerve (SetBelowChain S (m + 1))).obj d) : Prop :=
  ∀ j, x.obj j ≠ level (Fin.last (m + 1))

theorem face_shorten_app {d : SimplexCategoryᵒᵖ} {x : (nerve (SetBelowChain S (m + 1))).obj d}
    (h : AvoidsLast x) :
    (mapNerve face monotone_face).app d ((mapNerve shorten monotone_shorten).app d x) = x :=
  nerve_ext fun j => face_shorten _ (h j)

open Classical in
/-- The step of the induction. -/
theorem extendsOver_succ {q : X ⟶ B} (hq : IsRightFibration q)
    (φ : nerve (SetBelowChain S (m + 1)) ⟶ B)
    (hm : ExtendsOver q (mapNerve face monotone_face ≫ φ)) : ExtendsOver q φ := by
  intro Z C a ha
  let U := (chainBoundary S (m + 1)).unionProd C
  have hU₁ : (chainHorn S m).unionProd C ≤ U := fun d x hx =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp_right fun h => chainHorn_le S m d h)
  obtain ⟨g', hg', hg'a⟩ := exists_extension_chainHorn hq C (fst _ _ ≫ φ)
    (Subcomplex.homOfLE hU₁ ≫ a) (by rw [Category.assoc, ha]; rfl)
  have agree : ∀ (d : SimplexCategoryᵒᵖ) (w : (nerve (SetBelowChain S (m + 1)) ⊗ Z).obj d)
      (h₁ : w ∈ ((chainHorn S m).unionProd C).obj d) (h : w ∈ U.obj d),
      g'.app d w = a.app d ⟨w, h⟩ :=
    fun d w h₁ h => ConcreteCategory.congr_hom (congr_app hg'a d) ⟨w, h₁⟩
  let inU : nerve (SetBelowChain S m) ⊗ Z ⟶ (U : SSet.{u}) :=
    Subcomplex.lift (mapNerve face monotone_face ▷ Z) (by
      rintro d _ ⟨⟨x, z⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨Fin.last (m + 1), fun j => ?_⟩)
      change face (x.obj j) ≠ _
      cases x.obj j with
      | inl s => exact src_ne_level s _
      | inr i => exact fun e => (Fin.castSucc_lt_last i.down).ne (level_inj.1 e))
  obtain ⟨F, hF⟩ := exists_endsMap (C := C) (chainBoundary S m) (inU ≫ a)
    ((mapNerve face monotone_face ▷ Z) ≫ g') (by
      ext d ⟨⟨x, z⟩, hw⟩
      refine (agree d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 ?_) (inU.app d (x, z)).2).symm
      obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
      · exact Or.inl hz
      · refine Or.inr ⟨i, fun j e => hi j ?_⟩
        have e' : shorten (face (x.obj j)) = shorten (level i.castSucc) := congrArg shorten e
        rw [shorten_face] at e'
        exact e'.trans (shorten_face (level i)))
  have hFq : ∀ (d : SimplexCategoryᵒᵖ) w, q.app d (F.app d w) =
      φ.app d ((mapNerve face monotone_face).app d w.1.1) := fun d w => by
    rw [hF]
    split_ifs
    · exact ConcreteCategory.congr_hom (congr_app ha d) (inU.app d (w.1.1, w.1.2.1))
    · exact ConcreteCategory.congr_hom (congr_app hg' d) _
  obtain ⟨h, hh, hhF⟩ := hm (Z ⊗ Δ[1]) (endsUnion C) F (by ext d w; exact hFq d w)
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (SetBelowChain S m)).obj d)
      (z : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      ((x, z, t) : (nerve (SetBelowChain S m) ⊗ Z ⊗ Δ[1]).obj d) ∈
        ((chainBoundary S m).unionProd (endsUnion C)).obj d →
      h.app d (x, z, t) = if IsZero t then (inU ≫ a).app d (x, z)
        else g'.app d ((mapNerve face monotone_face).app d x, z) :=
    fun d x z t hw => (ConcreteCategory.congr_hom (congr_app hhF d) ⟨_, hw⟩).trans (hF d ⟨_, hw⟩)
  let u : (U : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun d => ↾fun w => if AvoidsLast w.1.1.1 then
          h.app d ((mapNerve shorten monotone_shorten).app d w.1.1.1, w.1.1.2, w.2)
        else a.app d w.1,
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        obtain ⟨⟨⟨x, z⟩, hw⟩, t⟩ := w
        change (if AvoidsLast ((nerve _).map θ x) then
            h.app d' ((mapNerve shorten monotone_shorten).app d' ((nerve _).map θ x),
              Z.map θ z, (Δ[1] : SSet.{u}).map θ t)
            else a.app d' ((U : SSet.{u}).map θ ⟨(x, z), hw⟩)) =
          X.map θ (if AvoidsLast x then
            h.app d ((mapNerve shorten monotone_shorten).app d x, z, t)
            else a.app d ⟨(x, z), hw⟩)
        by_cases hx : AvoidsLast x
        · rw [if_pos hx, if_pos (show AvoidsLast ((nerve _).map θ x) from fun j => hx _),
            NatTrans.naturality_apply (mapNerve shorten monotone_shorten) θ x]
          exact NatTrans.naturality_apply h θ
            (((mapNerve shorten monotone_shorten).app d x, z, t) :
              (nerve (SetBelowChain S m) ⊗ Z ⊗ Δ[1]).obj d)
        rw [if_neg hx]
        refine Eq.trans ?_ (NatTrans.naturality_apply a θ ⟨(x, z), hw⟩)
        by_cases hx' : AvoidsLast ((nerve _).map θ x)
        · rw [if_pos hx']
          have hU' : ((nerve _).map θ x, Z.map θ z) ∈
              ((chainHorn S m).unionProd C).obj d' := by
            refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
            obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
            · exact Or.inl (C.map θ hz)
            · obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
              · exact Or.inr ⟨i, fun j => hi _⟩
              · exact absurd hi hx
          refine (hval d' _ _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 ?_)).trans ?_
          · obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hU'
            · exact Or.inl (Or.inl hz)
            · refine Or.inr ⟨i, fun j e => hi j ?_⟩
              have e' : face (shorten (((nerve _).map θ x).obj j)) = face (level i) :=
                congrArg face e
              rwa [face_shorten _ (hx' j)] at e'
          · split_ifs
            · exact congrArg (a.app d') (Subtype.ext (Prod.ext (face_shorten_app hx') rfl))
            · rw [face_shorten_app hx']
              exact agree d' _ hU' _
        · rw [if_neg hx'] }
  refine exists_extension_of_homotopy hq g' hg' u ?_ ?_ ?_
  · ext d ⟨⟨⟨x, z⟩, hw⟩, t⟩
    change q.app d (if AvoidsLast x then _ else _) = φ.app d x
    split_ifs with hx
    · refine (ConcreteCategory.congr_hom (congr_app hh d) _).trans ?_
      exact congrArg (φ.app d) (face_shorten_app hx)
    · exact ConcreteCategory.congr_hom (congr_app ha d) _
  · ext d ⟨⟨x, z⟩, hw⟩
    change (if AvoidsLast x then _ else _) = a.app d ⟨(x, z), hw⟩
    split_ifs with hx
    · refine (hval d _ _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (Or.inr (Or.inl ⟨z, rfl⟩))))).trans ?_
      refine (if_pos fun _ => rfl).trans ?_
      exact congrArg (a.app d) (Subtype.ext (Prod.ext (face_shorten_app hx) rfl))
    · rfl
  · ext d ⟨⟨x, z⟩, hw⟩
    change (if AvoidsLast x then _ else _) = g'.app d (x, z)
    split_ifs with hx
    · refine (hval d _ _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl (Or.inr (Or.inr ⟨z, rfl⟩))))).trans ?_
      refine (if_neg fun h => absurd (h 0) (show (1 : Fin 2) ≠ 0 from by decide)).trans ?_
      exact congrArg (fun y => g'.app d (y, z)) (face_shorten_app hx)
    · refine (agree d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 ?_) hw).symm
      obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
      · exact Or.inl hz
      · obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
        · exact Or.inr ⟨i, hi⟩
        · exact absurd hi hx

/-- Extension from `S` to its cone gives extension from the join with the boundary, for every
length of the chain. -/
theorem extendsOver {q : X ⟶ B} (hq : IsRightFibration q) :
    ∀ {m : ℕ} (φ : nerve (SetBelowChain S m) ⟶ B),
      ExtendsOver q (mapNerve bottom monotone_bottom ≫ φ) → ExtendsOver q φ
  | 0, φ, h => by
    have e : mapNerve (bottom : SetBelowChain S 0 → SetBelowChain S 0) monotone_bottom = 𝟙 _ := by
      apply NatTrans.ext
      funext d
      refine ConcreteCategory.hom_ext _ _ fun x => nerve_ext fun j => ?_
      change bottom (x.obj j) = x.obj j
      cases x.obj j with
      | inl s => rfl
      | inr i => exact congrArg level (Subsingleton.elim (α := Fin 1) _ _)
    rwa [e, Category.id_comp] at h
  | m + 1, φ, h => by
    refine extendsOver_succ hq φ (extendsOver hq _ ?_)
    have e : mapNerve (bottom : SetBelowChain S 0 → SetBelowChain S m) monotone_bottom ≫
        mapNerve face monotone_face = mapNerve bottom monotone_bottom := by
      apply NatTrans.ext
      funext d
      refine ConcreteCategory.hom_ext _ _ fun x => nerve_ext fun j => ?_
      change face (bottom (x.obj j)) = bottom (x.obj j)
      cases x.obj j with
      | inl s => rfl
      | inr i => rfl
    rwa [← Category.assoc, e]

end SetBelowChain

end InfinityCat
