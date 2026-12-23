import Canon.HigherCat.KMonoidal
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.EmptyBase
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# The free monoid on one generator among Segal spaces

A chain in the category with one object and endomorphisms `ℕ` is a monotone sequence of natural
numbers starting at `0`.  The chains that rise by at most `p` are glued from those that rise by
less and the `p`-simplex along the union of its first and its last face, and into a Segal space
transformations extend uniquely along that union up to homotopy.  So transformations out of the
nerve into a Segal space are those out of the chains that rise by at most one.

## Main results

* `HigherCat.FreeMonoidNerve.rlp_monomorphisms_interval`: Segal spaces glue intervals.
* `HigherCat.UniversalElement.coherentNatSection_res`: the sections of evaluation are strictly
  natural in the represented diagram.
* `HigherCat.FreeMonoidNerve.rlp_monomorphisms_chains`: coherent maps out of the nerve are those
  out of the chains that rise by at most one.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra MorphismProperty

open scoped SSet.modelCategoryQuillen

universe u

namespace HigherCat

/-- The sections of evaluation at universal elements commute strictly with restriction. -/
theorem UniversalElement.coherentNatSection_res {D : Type} [SmallCategory D] {P P' : D ⥤ Type u}
    {c c' : D} (w : UniversalElement P c) (w' : UniversalElement P' c') (α : P' ⟶ P) {f : c ⟶ c'}
    (hf : w.arrow (α.app c' w'.elt) = f) (G : D ⥤ SSet.{u}) :
    w.coherentNatSection G ≫ coherentNat.res α G = G.map f ≫ w'.coherentNatSection G := by
  ext Δ y
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext q ⟨x, r⟩
  have hx : w.arrow (α.app σ.left x) = f ≫ w'.arrow x := by
    have e := NatTrans.naturality_apply α (w'.arrow x) w'.elt
    rw [w'.map_arrow] at e
    exact (congrArg w.arrow e).trans ((w.arrow_map_apply _ _).trans (congrArg (· ≫ _) hf))
  change (G.map (w.arrow (α.app σ.left x) ≫ σ.hom)).app q
      ((SSet.yonedaEquiv.symm y).app q r.2) =
    (G.map (w'.arrow x ≫ σ.hom)).app q ((SSet.yonedaEquiv.symm ((G.map f).app Δ y)).app q r.2)
  rw [hx, Category.assoc, Functor.map_comp]
  exact congrArg _ (congrArg (fun φ : SSet.stdSimplex.obj Δ.unop ⟶ G.obj c' => φ.app q r.2)
    (SSet.yonedaEquiv_symm_comp y (G.map f)) :)

/-- A universal element of a subdiagram is one of an equal subdiagram. -/
def UniversalElement.ofEq {D : Type} [SmallCategory D] {P : D ⥤ Type u} {U V : Subfunctor P}
    {c : D} (w : UniversalElement U.toFunctor c) (h : U = V) : UniversalElement V.toFunctor c where
  elt := ⟨w.elt.1, h ▸ w.elt.2⟩
  arrow q := w.arrow ⟨q.1, h ▸ q.2⟩
  map_arrow q := Subtype.ext (congrArg Subtype.val (w.map_arrow ⟨q.1, h ▸ q.2⟩) :)
  arrow_map f := w.arrow_map f

namespace FreeMonoidNerve

open coherentNat

/-- The category of indices of (r+1)-uple simplicial spaces. -/
abbrev Ix (r : ℕ) := (Fin (r + 1) → SimplexCategory)ᵒᵖ

variable {r : ℕ}

/-- A simplex regarded as a multi-index with zero entries after the first, functorially. -/
abbrev line : SimplexCategory ⥤ (Fin (r + 1) → SimplexCategory) :=
  Functor.pi' (Fin.cases (𝟭 SimplexCategory) fun _ => (Functor.const _).obj ⦋0⦌)

/-! ### Chains of natural numbers -/

/-- The chains in the category with one object and endomorphisms `ℕ`, as a diagram of sets. -/
abbrev chains : Ix r ⥤ Type u :=
  (Pi.eval (fun _ : Fin (r + 1) => SimplexCategory) 0).op ⋙ nerve (SingleObj (Multiplicative ℕ)) ⋙
    uliftFunctor.{u, 0}

/-- The height of a vertex of a chain: the composite of the arrows before it. -/
def height {d : Ix r} (x : (chains.{u} (r := r)).obj d) (i : Fin ((d.unop 0).len + 1)) : ℕ :=
  Multiplicative.toAdd (α := ℕ) (x.down.map (homOfLE (Fin.zero_le i)))

/-- The rise of a chain: the height of its last vertex. -/
def rise {d : Ix r} (x : (chains.{u} (r := r)).obj d) : ℕ := height x (Fin.last _)

theorem height_add {d : Ix r} (x : (chains.{u} (r := r)).obj d) {i j : Fin ((d.unop 0).len + 1)}
    (h : i ≤ j) :
    height x i + Multiplicative.toAdd (α := ℕ) (x.down.map (homOfLE h)) = height x j := by
  refine (Nat.add_comm _ _).trans (Eq.symm ?_)
  exact congrArg (Multiplicative.toAdd (α := ℕ))
    (x.down.map_comp (homOfLE (Fin.zero_le i)) (homOfLE h))

theorem height_zero {d : Ix r} (x : (chains.{u} (r := r)).obj d) : height x 0 = 0 :=
  congrArg (Multiplicative.toAdd (α := ℕ)) (x.down.map_id 0)

theorem height_mono {d : Ix r} (x : (chains.{u} (r := r)).obj d) : Monotone (height x) := fun _ _
    h =>
  (Nat.le_add_right _ _).trans_eq (height_add x h)

/-- Heights after a simplicial operator are heights measured from its first value. -/
theorem height_map {d d' : Ix r} (f : d ⟶ d') (x : (chains.{u} (r := r)).obj d)
    (i : Fin ((d'.unop 0).len + 1)) :
    height x ((f.unop 0).toOrderHom 0) + height ((chains.{u} (r := r)).map f x) i =
      height x ((f.unop 0).toOrderHom i) :=
  height_add x ((f.unop 0).toOrderHom.monotone (Fin.zero_le i))

theorem chains_ext {d : Ix r} {x y : (chains.{u} (r := r)).obj d}
    (h : ∀ i, height x i = height y i) :
    x = y := by
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  have e : Multiplicative.toAdd (α := ℕ) (x.down.map (homOfLE (leOfHom f))) =
      Multiplicative.toAdd (α := ℕ) (y.down.map (homOfLE (leOfHom f))) := by
    have hx := height_add x (leOfHom f)
    have hy := height_add y (leOfHom f)
    rw [h i, h j] at hx
    omega
  simpa using (Multiplicative.toAdd.injective e : x.down.map f = y.down.map f)

/-- The chain of a monotone sequence of natural numbers. -/
def ofSeq {d : Ix r} (g : Fin ((d.unop 0).len + 1) →o ℕ) : (chains.{u} (r := r)).obj d :=
  ULift.up
    { obj := fun _ => SingleObj.star _
      map := fun {i j} _ => (Multiplicative.ofAdd (g j - g i) : Multiplicative ℕ)
      map_id := fun i => congrArg Multiplicative.ofAdd (Nat.sub_self (g i))
      map_comp := fun {i j k} f₁ f₂ => by
        have h₁ := g.monotone (leOfHom f₁)
        have h₂ := g.monotone (leOfHom f₂)
        change Multiplicative.ofAdd (g k - g i) =
          Multiplicative.ofAdd ((g k - g j) + (g j - g i))
        exact congrArg Multiplicative.ofAdd (by omega) }

theorem height_ofSeq {d : Ix r} (g : Fin ((d.unop 0).len + 1) →o ℕ)
    (i : Fin ((d.unop 0).len + 1)) : height (ofSeq.{u} g) i = g i - g 0 :=
  rfl

/-- The chains that rise by at most `p`. -/
def risingAtMost (p : ℕ) : Subfunctor (chains.{u} (r := r)) where
  obj d := {x | rise x ≤ p}
  map f x hx := by
    have h₁ := height_map f x (Fin.last _)
    have h₂ := height_mono x (Fin.le_last ((f.unop 0).toOrderHom (Fin.last _)))
    change rise x ≤ p at hx
    change rise ((chains.{u} (r := r)).map f x) ≤ p
    simp only [rise] at hx ⊢
    omega

theorem risingAtMost_mono : Monotone (risingAtMost.{u} (r := r)) :=
  fun _ p' h _ x hx => (le_trans (show rise x ≤ _ from hx) h : rise x ≤ p')

/-! ### Simplices and their intervals -/

/-- The diagram of sets represented by the `p`-simplex. -/
abbrev simplex (p : ℕ) : Ix r ⥤ Type u := representablePresheaf.{u} (line.obj ⦋p⦌)

/-- The value of a simplex at a vertex. -/
def val {p : ℕ} {d : Ix r} (q : ((simplex.{u} (r := r)) p).obj d) (i : Fin ((d.unop 0).len + 1)) :
    ℕ :=
  ((q.down 0).toOrderHom i : ℕ)

theorem val_mono {p : ℕ} {d : Ix r} (q : ((simplex.{u} (r := r)) p).obj d) : Monotone (val q) :=
  fun _ _ h => (q.down 0).toOrderHom.monotone h

theorem val_le {p : ℕ} {d : Ix r} (q : ((simplex.{u} (r := r)) p).obj d)
    (i : Fin ((d.unop 0).len + 1)) :
    val q i ≤ p :=
  Nat.le_of_lt_succ ((q.down 0).toOrderHom i).isLt

theorem hom_line_ext {p : ℕ} {m : Fin (r + 1) → SimplexCategory} {f g : m ⟶ line.obj ⦋p⦌}
    (h : ∀ i, (((f 0).toOrderHom i : Fin (p + 1)) : ℕ) = ((g 0).toOrderHom i : Fin (p + 1))) :
    f = g := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (h i)))
  · exact @Subsingleton.elim _ (inferInstance : Subsingleton (m l.succ ⟶ ⦋0⦌)) _ _

/-- A map into a simplex regarded as a multi-index, from its values. -/
def toLine {m : Fin (r + 1) → SimplexCategory} {p : ℕ} (g : Fin ((m 0).len + 1) →o ℕ)
    (h : ∀ i, g i ≤ p) : m ⟶ line.obj ⦋p⦌ := fun j =>
  Fin.cases (motive := fun j => m j ⟶ line.obj ⦋p⦌ j)
    (SimplexCategory.Hom.mk ⟨fun i => ⟨g i, Nat.lt_succ_of_le (h i)⟩, fun _ _ e => g.monotone e⟩)
    (fun l => SimplexCategory.const (m l.succ) ⦋0⦌ 0) j

/-- The simplices with values between `a` and `b`. -/
def interval (N a b : ℕ) : Subfunctor ((simplex.{u} (r := r)) N) where
  obj _ := {q | ∀ i, a ≤ val q i ∧ val q i ≤ b}
  map f _ hq i := hq ((f.unop 0).toOrderHom i)

theorem interval_le {N a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    (interval.{u} (r := r)) N a b ≤ interval N a' b' :=
  fun _ _ hq i => ⟨ha.trans (hq i).1, (hq i).2.trans hb⟩

theorem interval_inf {N a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (interval.{u} (r := r)) N a b ⊓ interval N b c = interval N b b := by
  refine le_antisymm (fun d q hq i => ?_) (le_inf (interval_le hab le_rfl) (interval_le le_rfl hbc))
  exact ⟨(hq.2 i).1, (hq.1 i).2⟩

/-- The shift by `a` of the simplex of length `m`. -/
def shift (N a m : ℕ) (h : a + m ≤ N) : (line (r := r)).obj ⦋m⦌ ⟶ line.obj ⦋N⦌ :=
  line.map (SimplexCategory.subinterval (n := N) a m h)

theorem shift_apply (N a m : ℕ) (h : a + m ≤ N) (i : Fin (m + 1)) :
    (((shift (r := r) N a m h 0).toOrderHom i : Fin (N + 1)) : ℕ) = a + i :=
  Nat.add_comm _ _

/-- An interval is represented by its length. -/
def intervalUniversal (N a b m : ℕ) (hb : a + m = b) (h : b ≤ N) :
    UniversalElement ((interval.{u} (r := r)) N a b).toFunctor (op (line.obj ⦋m⦌)) where
  elt := ⟨ULift.up (shift (r := r) N a m (hb ▸ h)), fun i => by
    have hv := shift_apply (r := r) N a m (hb ▸ h) i
    have hi : (i : ℕ) < m + 1 := i.isLt
    change a ≤ (((shift (r := r) N a m (hb ▸ h) 0).toOrderHom i : Fin (N + 1)) : ℕ) ∧
      (((shift (r := r) N a m (hb ▸ h) 0).toOrderHom i : Fin (N + 1)) : ℕ) ≤ b
    omega⟩
  arrow {d} q := (toLine
      ⟨fun i => val q.1 i - a, fun _ _ e => Nat.sub_le_sub_right (val_mono q.1 e) a⟩
    (fun i => by
      have := (q.2 i).2
      change val q.1 i - a ≤ m
      omega)).op
  map_arrow q := Subtype.ext (ULift.ext _ _ (hom_line_ext fun i => by
    refine (shift_apply (r := r) N a m (hb ▸ h) _).trans ?_
    change a + (val q.1 i - a) = val q.1 i
    have := (q.2 i).1
    omega))
  arrow_map f := Quiver.Hom.unop_inj (hom_line_ext fun i => by
    have := shift_apply (r := r) N a m (hb ▸ h) ((f.unop 0).toOrderHom i)
    change (((shift (r := r) N a m (hb ▸ h) 0).toOrderHom ((f.unop 0).toOrderHom i) : Fin (N + 1))
        : ℕ) - a =
      (((f.unop 0).toOrderHom i : Fin (m + 1)) : ℕ)
    omega)

/-- The chain of a simplex. -/
def chainMap (p : ℕ) : (simplex.{u} (r := r)) p ⟶ (chains.{u} (r := r)) where
  app d := ↾fun q => ofSeq ⟨val q, val_mono q⟩
  naturality d d' f := by
    ext q
    refine chains_ext fun i => ?_
    have h := height_map f (ofSeq.{u} ⟨val q, val_mono q⟩) i
    simp only [height_ofSeq, OrderHom.coe_mk] at h
    change val q ((f.unop 0).toOrderHom i) - val q ((f.unop 0).toOrderHom 0) =
      height ((chains.{u} (r := r)).map f (ofSeq ⟨val q, val_mono q⟩)) i
    have h₁ : val q 0 ≤ val q ((f.unop 0).toOrderHom 0) := val_mono q (Fin.zero_le _)
    have h₂ : val q ((f.unop 0).toOrderHom 0) ≤ val q ((f.unop 0).toOrderHom i) :=
      val_mono q ((f.unop 0).toOrderHom.monotone (Fin.zero_le _))
    omega

/-- The chain of a simplex in an interval rises by at most its length. -/
def chainMapOn (p a b k : ℕ) (h : b ≤ a + k) :
    ((interval.{u} (r := r)) p a b).toFunctor ⟶ ((risingAtMost.{u} (r := r)) k).toFunctor where
  app d := ↾fun q => ⟨(chainMap p).app d q.1, by
    change val q.1 (Fin.last _) - val q.1 0 ≤ k
    have := (q.2 (Fin.last _)).2
    have := (q.2 0).1
    omega⟩
  naturality d d' f := by
    ext q
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply (chainMap p) f q.1

/-- The chains of simplices in the first or last face. -/
def chainMapFaces (p : ℕ) :
    ((interval.{u} (r := r)) (p + 1) 0 p ⊔ interval (p + 1) 1 (p + 1)).toFunctor ⟶
      ((risingAtMost.{u} (r := r)) p).toFunctor where
  app d := ↾fun q => ⟨(chainMap (p + 1)).app d q.1, by
    change val q.1 (Fin.last _) - val q.1 0 ≤ p
    rcases q.2 with hq | hq
    · have := (hq (Fin.last _)).2
      omega
    · have := (hq (Fin.last _)).2
      have := (hq 0).1
      omega⟩
  naturality d d' f := by
    ext q
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply (chainMap (p + 1)) f q.1

theorem faces_le (p : ℕ) :
    (interval.{u} (r := r)) (p + 1) 0 p ⊔ interval (p + 1) 1 (p + 1) ≤ interval (p + 1) 0 (p + 1) :=
  sup_le (interval_le le_rfl p.le_succ) (interval_le (Nat.zero_le 1) le_rfl)

variable (X : Ix r ⥤ SSet.{u})

/-- The chains that rise by at most `p + 1` are glued from those that rise by at most `p` and
the `(p + 1)`-simplex. -/
theorem isPullback_step (p : ℕ) :
    IsPullback (res (chainMapOn (p + 1) 0 (p + 1) (p + 1) (Nat.zero_add _).ge) X)
      (res (Subfunctor.homOfLe ((risingAtMost_mono.{u} (r := r)) p.le_succ)) X)
      (res (Subfunctor.homOfLe (faces_le p)) X) (res (chainMapFaces p) X) := by
  refine coherentNat.isPullback_precomp_of_glued (Subfunctor.homOfLe (faces_le p))
    (chainMapFaces p) (chainMapOn (p + 1) 0 (p + 1) (p + 1) (Nat.zero_add _).ge)
    (Subfunctor.homOfLe ((risingAtMost_mono.{u} (r := r)) p.le_succ)) ?_ ?_ ?_ ?_
  · ext d q
    exact Subtype.ext rfl
  · rintro d ⟨x, hx⟩
    have hb : ∀ i, height x i ≤ p + 1 := fun i => (height_mono x (Fin.le_last i)).trans hx
    refine ⟨⟨ULift.up (toLine ⟨height x, height_mono x⟩ hb), fun i => ⟨Nat.zero_le _, hb i⟩⟩, ?_⟩
    refine Subtype.ext (chains_ext fun i => ?_)
    change height x i - height x 0 = height x i
    rw [height_zero, Nat.sub_zero]
  · rintro d ⟨x, hx⟩
    have hb : ∀ i, height x i ≤ p := fun i => (height_mono x (Fin.le_last i)).trans hx
    refine ⟨⟨ULift.up (toLine ⟨height x, height_mono x⟩ fun i => (hb i).trans p.le_succ),
      Or.inl fun i => ⟨Nat.zero_le _, hb i⟩⟩, ?_⟩
    refine Subtype.ext (chains_ext fun i => ?_)
    change height x i - height x 0 = height x i
    rw [height_zero, Nat.sub_zero]
  · intro d q q' e
    have e' : ∀ i, val q.1 i - val q.1 0 = val q'.1 i - val q'.1 0 := fun i =>
      congrArg (fun x => height x i) (congrArg Subtype.val e)
    by_cases h : val q.1 (Fin.last _) - val q.1 0 ≤ p
    · have mem : ∀ q₀ : ((interval.{u} (r := r)) (p + 1) 0 (p + 1)).toFunctor.obj d,
          val q₀.1 (Fin.last _) - val q₀.1 0 ≤ p →
            q₀.1 ∈ ((interval.{u} (r := r)) (p + 1) 0 p ⊔ interval (p + 1) 1 (p + 1)).obj d := fun
                q₀ hr => by
        by_cases h0 : val q₀.1 0 = 0
        · refine Or.inl fun i => ⟨Nat.zero_le _, ?_⟩
          have := val_mono q₀.1 (Fin.le_last i)
          omega
        · refine Or.inr fun i => ⟨?_, val_le q₀.1 i⟩
          have := val_mono q₀.1 (Fin.zero_le i)
          omega
      refine Or.inr ⟨⟨q.1, mem q h⟩, ⟨q'.1, mem q' (e' _ ▸ h)⟩, rfl, rfl, ?_⟩
      refine Subtype.ext ?_
      exact (congrArg Subtype.val e :)
    · refine Or.inl (Subtype.ext (ULift.ext _ _ (hom_line_ext fun i => ?_)))
      change val q.1 i = val q'.1 i
      have h₁ := e' i
      have h₂ := e' (Fin.last _)
      have h₃ := val_le q.1 (Fin.last _)
      have h₄ := val_le q'.1 (Fin.last _)
      have h₅ := val_mono q.1 (Fin.zero_le i)
      have h₆ := val_mono q'.1 (Fin.zero_le i)
      omega

/-! ### Transformations into a Segal space -/

variable {X} (hK : ∀ d, SSet.KanComplex (X.obj d))

include hK

/-- Restriction along an injection, into a diagram of Kan complexes, is a Kan fibration. -/
theorem fibration_res {S T : Ix r ⥤ Type u} (α : S ⟶ T) (hα : ∀ d, Function.Injective (α.app d)) :
    Fibration (res α X) := by
  have := coherentNat.mono_whiskerRight_discrete α hα
  exact coherentNat.fibration_precomp_of_mono (Functor.whiskerRight α discrete) hK

/-- Into a Segal space, transformations out of the union of two adjacent intervals extend to
their hull, uniquely up to homotopy. -/
theorem rlp_monomorphisms_interval (hS : IsSegalSpace (line.op ⋙ X)) (N a m n : ℕ)
    (h : a + (m + n) ≤ N) :
    (monomorphisms SSet.{u}).rlp (res (Subfunctor.homOfLe (sup_le
      (interval_le.{u} (N := N) (le_refl a) (Nat.add_le_add_left (m.le_add_right n) a))
      (interval_le (Nat.le_add_right a m) (le_refl (a + (m + n)))))) X) := by
  let wW := intervalUniversal.{u} (r := r) N a _ (m + n) rfl h
  let wU := intervalUniversal.{u} (r := r) N a (a + m) m rfl (by omega)
  let wV := intervalUniversal.{u} (r := r) N (a + m) (a + (m + n)) n (by omega) h
  let wZ := (intervalUniversal.{u} (r := r) N (a + m) (a + m) 0 rfl (by omega)).ofEq
    (interval_inf (Nat.le_add_right a m) (by omega : a + m ≤ a + (m + n))).symm
  have : SSet.KanComplex (X.obj (op (line.obj ⦋m⦌))) := hK _
  have : SSet.KanComplex (X.obj (op (line.obj ⦋n⦌))) := hK _
  have : SSet.KanComplex (X.obj (op (line.obj ⦋0⦌))) := hK _
  have : ∀ T : Ix r ⥤ Type u, SSet.KanComplex (coherentNat (T ⋙ discrete) X) := fun T =>
    coherentNat.kanComplex_of_kanComplex hK
  let U := (interval.{u} (r := r)) N a (a + m)
  let V := (interval.{u} (r := r)) N (a + m) (a + (m + n))
  have := fibration_res hK (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))
    fun _ _ _ e => Subtype.ext (congrArg Subtype.val e :)
  have sq := coherentNat.isPullback_res_sup (G := X) U V
  have hsq : IsWeakEquivalence (hoPullback.lift sq.w) :=
    isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have : SSet.KanComplex ((line.op ⋙ X) _⦋m⦌) := hS.1 m
  have : SSet.KanComplex ((line.op ⋙ X) _⦋n⦌) := hS.1 n
  have : SSet.KanComplex ((line.op ⋙ X) _⦋0⦌) := hS.1 0
  have hl := (hS.2 m n).isWeakEquivalence_lift
  have eU : wU.coherentNatSection X ≫ res (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) X =
      X.map (line.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).op ≫
        wZ.coherentNatSection X :=
    wU.coherentNatSection_res wZ _ (Quiver.Hom.unop_inj (hom_line_ext fun i => by
      have := shift_apply (r := r) N (a + m) 0 (by omega) i
      have hi : (i : ℕ) < 1 := i.isLt
      change (((shift (r := r) N (a + m) 0 (by omega) 0).toOrderHom i : Fin (N + 1)) : ℕ) - a = m
      omega)) X
  have eV : wV.coherentNatSection X ≫ res (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) X =
      X.map (line.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op ≫ wZ.coherentNatSection X :=
    wV.coherentNatSection_res wZ _ (Quiver.Hom.unop_inj (hom_line_ext fun i => by
      have := shift_apply (r := r) N (a + m) 0 (by omega) i
      have hi : (i : ℕ) < 1 := i.isLt
      change (((shift (r := r) N (a + m) 0 (by omega) 0).toOrderHom i : Fin (N + 1)) : ℕ) -
          (a + m) = 0
      omega)) X
  have hmap := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (f := X.map (line.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))).op)
    (g := X.map (line.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op)
    (wU.isWeakEquivalence_section X) (wV.isWeakEquivalence_section X)
    (wZ.isWeakEquivalence_section X) eU.symm eV.symm
  have a₁ : wW.coherentNatSection X ≫ res (Subfunctor.homOfLe (interval_le.{u} (N := N)
        (le_refl a) (Nat.add_le_add_left (m.le_add_right n) a))) X =
      X.map (line.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega))).op ≫
        wU.coherentNatSection X :=
    wW.coherentNatSection_res wU _ (Quiver.Hom.unop_inj (hom_line_ext fun i => by
      have := shift_apply (r := r) N a m (by omega) i
      change (((shift (r := r) N a m (by omega) 0).toOrderHom i : Fin (N + 1)) : ℕ) - a = (i : ℕ)
          + 0
      omega)) X
  have a₂ : wW.coherentNatSection X ≫ res (Subfunctor.homOfLe (interval_le.{u} (N := N)
        (Nat.le_add_right a m) (le_refl (a + (m + n))))) X =
      X.map (line.map (SimplexCategory.subinterval (n := m + n) m n le_rfl)).op ≫
        wV.coherentNatSection X :=
    wW.coherentNatSection_res wV _ (Quiver.Hom.unop_inj (hom_line_ext fun i => by
      have := shift_apply (r := r) N (a + m) n (by omega) i
      change (((shift (r := r) N (a + m) n (by omega) 0).toOrderHom i : Fin (N + 1)) : ℕ) - a =
          (i : ℕ) + m
      omega)) X
  refine coherentNat.rlp_monomorphisms_res _ (fun _ _ _ e => Subtype.ext (congrArg Subtype.val e :))
    hK (IsWeakEquivalence.of_comp_left (wW.isWeakEquivalence_section X)
      (IsWeakEquivalence.of_comp_right hsq ?_))
  have h' := hl.comp hmap
  rw [hoPullback.lift_map] at h'
  rw [hoPullback.comp_lift]
  exact (congrArg IsWeakEquivalence (hoPullback.lift_congr _ a₁ a₂)).mpr h'

/-- Restriction of a simplex to the union of its first and last face lifts against
monomorphisms, from length two on. -/
theorem rlp_monomorphisms_faces (hS : IsSegalSpace (line.op ⋙ X)) (p : ℕ) :
    (monomorphisms SSet.{u}).rlp (res (Subfunctor.homOfLe ((faces_le.{u} (r := r)) (p + 1))) X) :=
        by
  let N := p + 1 + 1
  let F := (interval.{u} (r := r)) N 0 (p + 1)
  let L := (interval.{u} (r := r)) N 1 N
  let E := (interval.{u} (r := r)) N (p + 1) N
  have hE : E ≤ L := interval_le (by omega) le_rfl
  have h₀ := rlp_monomorphisms_interval hK hS N 0 (p + 1) 1 (by omega)
  have h₁ := rlp_monomorphisms_interval hK hS N 1 p 1 (by omega)
  -- the first face and the last edge, and the last face
  have hWL : (F ⊔ E) ⊓ L = interval N 1 (p + 1) ⊔ E := by
    rw [Subfunctor.max_min, inf_eq_left.2 hE]
    refine congrArg (· ⊔ E) (le_antisymm (fun d q hq i => ⟨(hq.2 i).1, (hq.1 i).2⟩)
      (le_inf (interval_le (Nat.zero_le 1) le_rfl) (interval_le le_rfl (by omega))))
  have e₁ : (monomorphisms SSet.{u}).rlp
      (res (Subfunctor.homOfLe (inf_le_right : (F ⊔ E) ⊓ L ≤ L)) X) := by
    have key : ∀ (b c : ℕ) (U : Subfunctor ((simplex.{u} (r := r)) N))
        (_ : U = interval N 1 b ⊔ interval N b c)
        (hU : U ≤ interval N 1 c), b = 1 + p → c = 1 + (p + 1) →
        (monomorphisms SSet.{u}).rlp (res (Subfunctor.homOfLe hU) X) := by
      rintro b c U rfl hU rfl rfl
      exact h₁
    exact key (p + 1) N _ hWL inf_le_right (by omega) (by omega)
  have e₀ : ∀ (b c : ℕ) (hle : (interval.{u} (r := r)) N 0 b ⊔ interval N b c ≤ interval N 0 c), b
      = 0 + (p + 1) →
      c = 0 + (p + 1 + 1) → (monomorphisms SSet.{u}).rlp (res (Subfunctor.homOfLe hle) X) := by
    rintro b c hle rfl rfl
    exact h₀
  have hW : F ⊔ E ⊔ L = F ⊔ L := by rw [sup_assoc, sup_eq_right.2 hE]
  -- transformations out of both faces restrict to the first face and the last edge
  have e₂ : ∀ (V : Subfunctor ((simplex.{u} (r := r)) N)) (_ : V = F ⊔ E ⊔ L) (hV : F ⊔ E ≤ V),
      (monomorphisms SSet.{u}).rlp (res (Subfunctor.homOfLe hV) X) := by
    rintro V rfl hV
    exact (MorphismProperty.rlp _).of_isPullback
      (coherentNat.isPullback_res_sup (F ⊔ E) L).flip e₁
  have hFE : F ⊔ E ≤ F ⊔ L := sup_le_sup_left hE F
  have h₂ := e₂ _ hW.symm hFE
  have h₃ := e₀ (p + 1) N
      (sup_le (interval_le le_rfl (by omega)) (interval_le (Nat.zero_le _) le_rfl))
    (by omega) (by omega)
  refine coherentNat.rlp_monomorphisms_res _ (fun _ _ _ e => Subtype.ext (congrArg Subtype.val e :))
    hK (IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_rlp_monomorphisms h₂) ?_)
  exact isWeakEquivalence_of_rlp_monomorphisms h₃

/-- Into a Segal space, transformations out of the chains that rise by at most one determine
those out of all chains. -/
theorem rlp_monomorphisms_chains (hS : IsSegalSpace (line.op ⋙ X)) :
    (monomorphisms SSet.{u}).rlp (res ((risingAtMost.{u} (r := r)) 1).ι X) :=
  coherentNat.rlp_monomorphisms_res_of_exhaustion (fun p => (risingAtMost.{u} (r := r)) (p + 1))
    (fun _ _ h => risingAtMost_mono (Nat.succ_le_succ h))
    (fun _ x => ⟨rise x, Nat.le_succ _⟩) fun p =>
    (MorphismProperty.rlp _).of_isPullback (isPullback_step X (p + 1))
      (rlp_monomorphisms_faces hK hS p)

omit hK in
/-- The slice of an (r+1)-uple simplicial space in its first direction at zero indices is its
restriction along the inclusion of simplices as multi-indices. -/
theorem isSegalSpace_line {Y : NUpleSimplicialSpace.{u} (r + 1)} (hY : IsNUpleSegal Y) :
    IsSegalSpace (line.op ⋙ Y) := by
  have h := hY 0 fun _ => ⦋0⦌
  have e : sliceFunctor (0 : Fin (r + 1)) (fun _ => ⦋0⦌) = line :=
    congrArg Functor.pi' (funext fun j => Fin.cases (if_pos rfl)
      (fun l => if_neg (Fin.succ_ne_zero l)) j)
  unfold NUpleSimplicialSpace.slice at h
  rwa [e] at h

end FreeMonoidNerve

end HigherCat
