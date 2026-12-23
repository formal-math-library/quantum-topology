import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SpanSlice
import Canon.Lemmas.FurtherNotions.StableExample.PlaceChains

/-!
# Families of cones on the integers

In the full subcategory of a differential graded nerve on a set of objects let a diagram on the
adjacent integers have a universal cocone with apex `T`, and let `s` be an initial arrow out
of `T`.  A family of cones on the integers that is read through `s` at its first place extends
whenever it is given on the chains that miss one of the places after the integers.  Every diagram
on the integers is the start of such a cone.

## Main results

* `FurtherNotions.StableExample.Places.exists_extension_of_isStronglyInitial`: the extension.
* `FurtherNotions.StableExample.Places.exists_tower`: the cone.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.RightCompleteness FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace FurtherNotions.StableExample

open EnrichedDGCategory Simplex

/-- A functional relation between simplices that passes to faces and degeneracies is a map. -/
theorem exists_hom_of_relation {W U : SSet.{t}} (R : ∀ n : ℕ, W _⦋n⦌ → U _⦋n⦌ → Prop)
    (hmap : ∀ {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) {x : W _⦋n⦌} {y : U _⦋n⦌},
      R n x y → R m (W.map θ.op x) (U.map θ.op y))
    (hy : ∀ n x, ∃ y, R n x y) (hy' : ∀ n x y y', R n x y → R n x y' → y = y') :
    ∃ φ : W ⟶ U, ∀ n x, R n x (φ.app (op ⦋n⦌) x) := by
  choose f hf using hy
  exact ⟨{ app := fun d => ↾fun x => f d.unop.len x
           naturality := fun d e θ => ConcreteCategory.hom_ext _ _ fun x =>
            hy' e.unop.len _ _ _ (hf _ _)
              (hmap (m := e.unop.len) (n := d.unop.len) θ.unop (hf _ x)) },
    fun n x => hf n x⟩

namespace Places

variable {r : ℕ} {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}
  {T : C}

section Glue

variable {q : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ dgNerve k C} {c : TopCocone q T}
  {y : Simplex k C (r + 1)} {z : ℤ → Simplex k C (1 + r + 1)}

/-- Restriction of a simplex over two adjacent integers to one of them. -/
theorem isThrough_levelVertex {l m : ℤ} {z : Simplex k C (1 + r + 1)}
    (h : IsThrough (c.simplex (levelEdge l)) y z) (i : Fin (1 + 1))
    (hi : levelOf (levelEdge.{max u v} l) i = m) :
    IsThrough (c.simplex (levelVertex m)) y
      (z.map (joinHom (b := 0) (OrderHom.const _ i) OrderHom.id)) := by
  have e := h.map (b := 0) (OrderHom.const _ i) OrderHom.id
  rw [extendFirst_id, map_self, c.map_extendLast] at e
  subst hi
  convert e
  refine Eq.symm ((eq_levelVertex _).trans ?_)
  rfl

variable (hz : ∀ l, IsThrough (c.simplex (levelEdge l)) y (z l))
include hz

/-- The simplices over two adjacent pairs of integers agree on a chain that meets only the common
integer. -/
theorem map_position_succ {d : ℕ} {l : ℤ} {x : (nerve (Places.{max u v} r)) _⦋d⦌}
    (hx : ∀ i a, chainHom x i = low a → a = l + 1) :
    (z l).map ((position r l).comp (chainHom x)) =
      (z (l + 1)).map ((position r (l + 1)).comp (chainHom x)) := by
  let ψ : Places.{max u v} r →o Fin (0 + r + 1 + 1) :=
    elim (OrderHom.const _ (joinLeft 0 r 0)) (joinRight 0 r) fun _ _ => Fin.mk_le_mk.2 (by omega)
  have h := (isThrough_levelVertex (m := l + 1) (hz l) 1 rfl).unique
    (isThrough_levelVertex (hz (l + 1)) 0 rfl)
  have e : ∀ {b : Fin (1 + 1)} {m : ℤ}, (∀ i a, chainHom x i = low a →
      position r m (low.{max u v} a) = joinLeft 1 r b) →
        (joinHom (OrderHom.const _ b) OrderHom.id).comp (ψ.comp (chainHom x)) =
          (position r m).comp (chainHom x) := fun {b m} hb => by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    change joinHom _ _ (ψ (chainHom x i)) = position r m (chainHom x i)
    obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x i)
    · rw [← ha, hb i a ha.symm]
      exact joinHom_joinLeft _ _ 0
    · rw [← hj]
      exact joinHom_joinRight _ _ j
  rw [← e fun i a ha => position_of_lt (by rw [hx i a ha]; omega),
    ← e fun i a ha => position_of_le (by rw [hx i a ha])]
  exact congrArg (Simplex.map · (ψ.comp (chainHom x))) h

/-- The simplices over pairs of adjacent integers agree on the chains near both. -/
theorem map_position_eq {d : ℕ} {l l' : ℤ} {x : (nerve (Places.{max u v} r)) _⦋d⦌}
    (h : IsNear l x) (h' : IsNear l' x) :
    (z l).map ((position r l).comp (chainHom x)) =
      (z l').map ((position r l').comp (chainHom x)) := by
  by_cases hx : ∃ i a, chainHom x i = low a
  · obtain ⟨i, a, ha⟩ := hx
    have h₁ := h i a ha
    have h₂ := h' i a ha
    obtain rfl | rfl | rfl : l = l' ∨ l' = l + 1 ∨ l = l' + 1 := by omega
    · rfl
    · exact map_position_succ hz fun j b hb => by
        have := h j b hb
        have := h' j b hb
        omega
    · exact (map_position_succ hz fun j b hb => by
        have := h j b hb
        have := h' j b hb
        omega).symm
  · let χ : Places.{max u v} r →o Fin (r + 1) :=
      elim (OrderHom.const _ 0) OrderHom.id fun _ _ => Fin.zero_le _
    have e : ∀ m, (joinRight 1 r).comp (χ.comp (chainHom x)) = (position r m).comp (chainHom x) :=
      fun m => OrderHom.ext _ _ (funext fun i => by
        change joinRight 1 r (χ (chainHom x i)) = position r m (chainHom x i)
        obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x i)
        · exact absurd ⟨i, a, ha.symm⟩ hx
        · rw [← hj]
          rfl)
    rw [← e l, ← e l']
    exact congrArg (Simplex.map · (χ.comp (chainHom x)))
      ((hz l).map_right.trans (hz l').map_right.symm)

/-- **Gluing over pairs of adjacent integers.** -/
theorem exists_glue [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hP : ∀ l i, (z l).obj i ∈ P)
    (f : (chainsWith (Misses.{max u v} (r := r)) misses_anti : SSet.{max u v}) ⟶
      (objectsIn k P : SSet.{max u v}))
    (hf : ∀ {d : ℕ} (l : ℤ)
      (x : (chainsWith (Misses.{max u v} (r := r)) misses_anti : SSet.{max u v}) _⦋d⦌),
        IsNear l x.1 → (f.app _ x).1 = (z l).map ((position r l).comp (chainHom x.1))) :
    ∃ g : nerve (Places.{max u v} r) ⟶ (objectsIn k P : SSet.{max u v}),
      (chainsWith Misses misses_anti).ι ≫ g = f ∧
        ∀ {d : ℕ} (l : ℤ) (x : (nerve (Places.{max u v} r)) _⦋d⦌), IsNear l x →
          (g.app _ x).1 = (z l).map ((position r l).comp (chainHom x)) := by
  have hnear : ∀ {d : ℕ} {l : ℤ} {x : (nerve (Places.{max u v} r)) _⦋d⦌}, IsNear l x →
      IsGiven (Set.range x.obj) := fun {d l x} hx => .inr fun a b ha hb => by
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have := hx i a hi
    have := hx j b hj
    omega
  obtain ⟨g₀, hg₀⟩ := exists_hom_of_relation
    (W := (chainsWith (IsGiven.{max u v} (r := r)) isGiven_anti : SSet.{max u v}))
    (U := (objectsIn k P : SSet.{max u v})) (fun d x w =>
      (∃ h : Misses (Set.range x.1.obj), w = f.app (op ⦋d⦌) ⟨x.1, h⟩) ∨
        ∃ l, IsNear l x.1 ∧ w.1 = (z l).map ((position r l).comp (chainHom x.1)))
    (by
      rintro m n θ x w (⟨h, rfl⟩ | ⟨l, h, hw⟩)
      · exact .inl ⟨misses_anti (Set.range_comp_subset_range θ.toOrderHom _) h,
          (NatTrans.naturality_apply f _ _).symm⟩
      · exact .inr ⟨l, fun i => h (θ.toOrderHom i), congrArg (Simplex.map · θ.toOrderHom) hw⟩)
    (fun d x => by
      obtain h | h := x.2
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · obtain ⟨l, hl⟩ : ∃ l, IsNear l x.1 := by
          obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x.1 0)
          · refine ⟨a, fun i b hb => ?_⟩
            have h₁ : a ≤ b := low_le_low.1 (ha.trans_le
              (((chainHom x.1).monotone (Fin.zero_le i)).trans_eq hb))
            have h₂ := h a b ⟨0, ha.symm⟩ ⟨i, hb⟩
            omega
          · exact ⟨0, fun i b hb => (not_high_le_low b j (hj.trans_le
              (((chainHom x.1).monotone (Fin.zero_le i)).trans_eq hb))).elim⟩
        exact ⟨⟨_, (mem_objectsIn_iff _).2 fun i => hP l _⟩, .inr ⟨l, hl, rfl⟩⟩)
    (by
      rintro d x w w' (⟨h, rfl⟩ | ⟨l, h, hw⟩) (⟨h', rfl⟩ | ⟨l', h', hw'⟩)
      · rfl
      · exact Subtype.ext ((hf l' ⟨x.1, h⟩ h').trans hw'.symm)
      · exact Subtype.ext (hw.trans (hf l ⟨x.1, h'⟩ h).symm)
      · exact Subtype.ext (hw.trans ((map_position_eq hz h h').trans hw'.symm)))
  obtain ⟨g, hg⟩ := exists_extension g₀
  have hg' : ∀ {d : ℕ} (x : (nerve (Places.{max u v} r)) _⦋d⦌) (hx : IsGiven (Set.range x.obj)),
      g.app (op ⦋d⦌) x = g₀.app (op ⦋d⦌) ⟨x, hx⟩ := fun {d} x hx =>
    congrArg (fun φ => φ.app (op ⦋d⦌) ⟨x, hx⟩) hg
  refine ⟨g, ?_, fun {d} l x hx => ?_⟩
  · ext ⟨⟨d⟩⟩ x
    refine (hg' x.1 (.inl x.2)).trans ?_
    obtain ⟨h, e⟩ | ⟨l, h, e⟩ := hg₀ d ⟨x.1, .inl x.2⟩
    · exact e
    · exact Subtype.ext (e.trans (hf l x h).symm)
  · rw [hg' x (hnear hx)]
    obtain ⟨h, e⟩ | ⟨l', h, e⟩ := hg₀ d ⟨x, hnear hx⟩
    · rw [e]
      exact hf l ⟨x, h⟩ hx
    · exact e.trans (map_position_eq hz h hx)

end Glue

variable {p : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}
  {b : TopCocone (p ≫ (objectsIn k P).ι) T}

/-- A map on chains commutes with restriction. -/
theorem val_app_map
    (f : (chainsWith (Misses.{max u v} (r := r)) misses_anti : SSet.{max u v}) ⟶
      (objectsIn k P : SSet.{max u v})) {d e : ℕ} (φ : Fin (e + 1) →o Fin (d + 1))
    {x : (nerve (Places.{max u v} r)) _⦋d⦌} {x' : (nerve (Places.{max u v} r)) _⦋e⦌}
    (hx : Misses (Set.range x.obj)) (hx' : Misses (Set.range x'.obj))
    (h : (nerve (Places.{max u v} r)).map (X := op ⦋d⦌) (Y := op ⦋e⦌)
      (SimplexCategory.mkHom φ).op x = x') :
    Simplex.map (f.app (op ⦋d⦌) ⟨x, hx⟩).1 φ = (f.app (op ⦋e⦌) ⟨x', hx'⟩).1 := by
  subst h
  exact congrArg Subtype.val (NatTrans.naturality_apply f (X := op ⦋d⦌) (Y := op ⦋e⦌)
    (SimplexCategory.mkHom φ).op ⟨x, hx⟩).symm

/-- The tail of a family of cones is unique. -/
theorem tail_unique (hb : b.IsUniversal P) {m : ℕ} {y y' : (apexSlice k P T) _⦋m⦌}
    (z : ∀ a, (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌ → Simplex k C (a + m + 1))
    (h : ∀ a κ, IsThrough (b.simplex κ) y.1 (z a κ))
    (h' : ∀ a κ, IsThrough (b.simplex κ) y'.1 (z a κ)) : y = y' :=
  Subtype.ext (hb.eq_of_isThrough y.2.1 y'.2.1
    ((h 0 (levelVertex 0)).map_right.symm.trans (h' 0 (levelVertex 0)).map_right) y.2.2 z h h')

/-- **The tails of a family of cones.** -/
theorem exists_tails (hb : b.IsUniversal P)
    (f : (chainsWith (Misses.{max u v} (r := r)) misses_anti : SSet.{max u v}) ⟶
      (objectsIn k P : SSet.{max u v}))
    (hf : ∀ {a : ℕ} (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      f.app (op ⦋a⦌) ⟨(lows r).app _ κ.1, misses_lows κ.1⟩ = p.app _ κ) :
    ∃ σ : (∂Δ[r] : SSet.{max u v}) ⟶ apexSlice k P T,
      ∀ (m : ℕ) (t : (∂Δ[r] : SSet.{max u v}) _⦋m⦌) (a : ℕ)
        (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
        IsThrough (b.simplex κ) (σ.app _ t).1
          (f.app (op ⦋a + m + 1⦌) ⟨joinChain κ.1 (stdSimplex.asOrderHom t.1),
            misses_joinChain κ.1 t.2⟩).1 := by
  refine exists_hom_of_relation (W := (∂Δ[r] : SSet.{max u v})) (U := apexSlice k P T)
    (fun m t y => ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      IsThrough (b.simplex κ) y.1 (f.app (op ⦋a + m + 1⦌)
        ⟨joinChain κ.1 (stdSimplex.asOrderHom t.1), misses_joinChain κ.1 t.2⟩).1) ?_ ?_ ?_
  · intro m n θ t y h a κ
    refine Eq.mp (congrArg (IsThrough (b.simplex κ) _) ?_)
      (isThrough_map_right (h a κ) θ.toOrderHom)
    refine val_app_map f _ _ _ ((map_joinChain κ.1 _ OrderHom.id θ.toOrderHom).trans ?_)
    exact congrArg (joinChain · _)
      (ConcreteCategory.congr_hom ((nerve Level.{max u v}).map_id (op ⦋a⦌)) κ.1)
  · intro m t
    have hm : Misses (Set.range (highs (stdSimplex.asOrderHom t.1) :
        (nerve (Places.{max u v} r)) _⦋m⦌).obj) := by
      obtain ⟨i, hi⟩ := not_forall.1 t.2
      exact ⟨i, fun ⟨j, hj⟩ => hi ⟨j, high_injective hj⟩⟩
    obtain ⟨y, h₀, h₁, hy⟩ := hb.exists_tail
      (f.app (op ⦋m⦌) ⟨highs (stdSimplex.asOrderHom t.1), hm⟩).1
      ((mem_objectsIn_iff _).1 (f.app (op ⦋m⦌) ⟨highs (stdSimplex.asOrderHom t.1), hm⟩).2)
      (fun a κ => (f.app (op ⦋a + m + 1⦌) ⟨joinChain κ.1 (stdSimplex.asOrderHom t.1),
        misses_joinChain κ.1 t.2⟩).1)
      (fun a κ => (val_app_map f _ _ _ (map_joinLeft κ.1 _)).trans (congrArg Subtype.val (hf κ)))
      (fun a κ => val_app_map f _ _ _ (map_joinRight κ.1 _))
      (fun g κ => (val_app_map f _ _ _ (map_joinChain κ.1 _ g OrderHom.id)).symm)
    refine ⟨⟨y, h₀, fun j => ?_⟩, hy⟩
    rw [show y.obj j.succ = (y.map (Fin.succOrderEmb _).toOrderHom).obj j from rfl, h₁]
    exact (mem_objectsIn_iff _).1 (f.app (op ⦋m⦌) ⟨highs (stdSimplex.asOrderHom t.1), hm⟩).2 j
  · intro m t y y' h h'
    exact tail_unique hb _ h h'

/-- The vertices of a cone. -/
theorem obj_mem_of_isThrough {m a : ℕ} {y : (apexSlice k P T) _⦋m⦌}
    {κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌} {z : Simplex k C (a + m + 1)}
    (h : IsThrough (b.simplex κ) y.1 z) (i : Fin (a + m + 1 + 1)) : z.obj i ∈ P :=
  obj_mem_of_join
    (by
      rw [h.map_left, b.map_castSucc]
      exact (mem_objectsIn_iff _).1 (p.app (op ⦋a⦌) κ).2)
    (by
      rw [h.map_right]
      exact y.2.2) i

/-- **A family of cones that starts at an initial one extends.** -/
theorem exists_extension_of_isStronglyInitial [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hb : b.IsUniversal P) {s : (apexSlice k P T) _⦋0⦌} (hs : IsStronglyInitial s)
    (f : (chainsWith (Misses.{max u v} (r := r + 1)) misses_anti : SSet.{max u v}) ⟶
      (objectsIn k P : SSet.{max u v}))
    (hf : ∀ {a : ℕ} (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      f.app (op ⦋a⦌) ⟨(lows (r + 1)).app _ κ.1, misses_lows κ.1⟩ = p.app _ κ)
    (h₀ : ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌) h,
      IsThrough (b.simplex κ) s.1 (f.app (op ⦋a + 0 + 1⦌)
        ⟨joinChain κ.1 (OrderHom.const (Fin (0 + 1)) 0), h⟩).1) :
    ∃ g : nerve (Places.{max u v} (r + 1)) ⟶ (objectsIn k P : SSet.{max u v}),
      (chainsWith Misses misses_anti).ι ≫ g = f := by
  obtain ⟨σ, hσ⟩ := exists_tails hb f hf
  obtain ⟨τ, hτ⟩ := hs r σ (tail_unique hb _ (hσ 0 (boundaryVertex r 0)) fun a κ => h₀ a κ _)
  let y := SSet.yonedaEquiv τ
  choose z hz using fun l => exists_isThrough (b.simplex (levelEdge l)) y.1
    ((b.last _).trans y.2.1.symm)
  have hP : ∀ l i, (z l).obj i ∈ P := fun l => obj_mem_of_isThrough (hz l)
  obtain ⟨g, hg, -⟩ := exists_glue hz hP f fun {d} l x hx => by
    obtain ⟨i, hi⟩ := x.2
    obtain ⟨ψ, hψ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (n := 1 + (r + 1))
      (SimplexCategory.mkHom ((position (r + 1) l).comp (chainHom x.1))) (joinRight 1 (r + 1) i)
      fun w hw => by
        change position (r + 1) l (chainHom x.1 w) = _ at hw
        obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x.1 w)
        · rw [← ha] at hw
          rcases le_or_gt a l with h | h
          · rw [position_of_le h] at hw
            exact absurd (congrArg Fin.val hw) (show ¬ (0 : ℕ) = 1 + 1 + i by omega)
          · rw [position_of_lt h] at hw
            exact absurd (congrArg Fin.val hw) (show ¬ (1 : ℕ) = 1 + 1 + i by omega)
        · rw [← hj] at hw
          have : 1 + 1 + (j : ℕ) = 1 + 1 + i := congrArg Fin.val hw
          exact hi ⟨w, hj.symm.trans (congrArg high (Fin.ext (by omega)))⟩
    let t : (∂Δ[r + 1] : SSet.{max u v}) _⦋r⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ i), fun h =>
        (h i).elim fun j => Fin.succAbove_ne i j⟩
    have hδ : joinHom (OrderHom.id (α := Fin (1 + 1))) (SimplexCategory.δ i).toOrderHom =
        (SimplexCategory.δ (n := 1 + (r + 1)) (joinRight 1 (r + 1) i)).toOrderHom := by
      refine OrderHom.ext _ _ (funext fun w => ?_)
      change _ = (joinRight 1 (r + 1) i).succAbove w
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := join_cases w
      · rw [joinHom_joinLeft]
        exact (Fin.succAbove_of_castSucc_lt (joinRight 1 (r + 1) i) (joinLeft 1 r j) (Fin.lt_def.2
          (show (j : ℕ) < 1 + 1 + i by omega))).symm
      · rw [joinHom_joinRight]
        change joinRight 1 (r + 1) (i.succAbove j) = _
        rcases lt_or_ge j.castSucc i with h | h
        · rw [Fin.succAbove_of_castSucc_lt _ _ h]
          exact (Fin.succAbove_of_castSucc_lt (joinRight 1 (r + 1) i) (joinRight 1 r j)
            (Fin.lt_def.2 (show 1 + 1 + (j : ℕ) < 1 + 1 + i from Nat.add_lt_add_left h _))).symm
        · rw [Fin.succAbove_of_le_castSucc _ _ h]
          exact (Fin.succAbove_of_le_castSucc (joinRight 1 (r + 1) i) (joinRight 1 r j)
            (Fin.le_def.2 (show 1 + 1 + (i : ℕ) ≤ 1 + 1 + j from Nat.add_le_add_left h _))).symm
    have ht : σ.app _ t = (apexSlice k P T).map (SimplexCategory.δ i).op y := by
      rw [← hτ]
      exact (congrArg (τ.app (op ⦋r⦌)) (stdSimplex.objEquiv.injective
        (Category.comp_id (SimplexCategory.δ i)).symm)).trans
          (NatTrans.naturality_apply τ (SimplexCategory.δ i).op _)
    have e := (isThrough_map_right (hz l) (SimplexCategory.δ i).toOrderHom).unique
      (Eq.mp (congrArg (fun s : (apexSlice k P T) _⦋r⦌ => IsThrough (b.simplex (levelEdge l)) s.1 _)
        ht) (hσ r t 1 (levelEdge l)))
    have hpos : (position (r + 1) l).comp (chainHom x.1) =
        (joinHom OrderHom.id (SimplexCategory.δ i).toOrderHom).comp ψ.toOrderHom := by
      rw [hδ]
      exact congrArg SimplexCategory.Hom.toOrderHom hψ
    have hchain : (nerve (Places.{max u v} (r + 1))).map (X := op ⦋1 + (r + 1) + 1⦌)
        (Y := op ⦋1 + r + 1⦌) (SimplexCategory.mkHom
          (joinHom OrderHom.id (SimplexCategory.δ i).toOrderHom)).op
        (joinChain (levelEdge.{max u v} l).1 OrderHom.id) =
          joinChain (levelEdge.{max u v} l).1 (stdSimplex.asOrderHom t.1) :=
      (map_joinChain _ _ _ _).trans (congrArg (joinChain · _)
        (ConcreteCategory.congr_hom ((nerve Level.{max u v}).map_id (op ⦋1⦌)) _))
    rw [hpos]
    refine Eq.symm ((congrArg (Simplex.map · ψ.toOrderHom) e).trans
      (val_app_map f ψ.toOrderHom _ x.2 ?_))
    rw [← hchain]
    refine Eq.trans ?_ (map_position hx)
    rw [hpos]
    rfl
  exact ⟨g, hg⟩

/-- **A diagram on the integers extends by a simplex out of the apex.** -/
theorem exists_tower [Quasicategory (objectsIn k P : SSet.{max u v})]
    (G : nerve Level.{max u v} ⟶ (objectsIn k P : SSet.{max u v})) (hp : adjacentChains.ι ≫ G = p)
    (b : TopCocone (p ≫ (objectsIn k P).ι) T) (s : (apexSlice k P T) _⦋0⦌) :
    ∃ g : nerve (Places.{max u v} 0) ⟶ (objectsIn k P : SSet.{max u v}), lows 0 ≫ g = G ∧
      ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
        IsThrough (b.simplex κ) s.1
          (g.app (op ⦋a + 0 + 1⦌) (joinChain κ.1 OrderHom.id)).1 := by
  obtain ⟨f, hf⟩ := exists_hom_of_relation
    (W := (chainsWith (Misses.{max u v} (r := 0)) misses_anti : SSet.{max u v}))
    (U := (objectsIn k P : SSet.{max u v})) (fun d x w =>
      ∃ κ, (lows 0).app (op ⦋d⦌) κ = x.1 ∧ w = G.app (op ⦋d⦌) κ)
    (by
      rintro m n θ x _ ⟨κ, hκ, rfl⟩
      exact ⟨(nerve Level.{max u v}).map θ.op κ, (NatTrans.naturality_apply (lows 0) _ _).trans
        (congrArg ((nerve (Places.{max u v} 0)).map θ.op) hκ),
          (NatTrans.naturality_apply G _ _).symm⟩)
    (fun d x => (exists_lows_eq x.2).elim fun κ hκ => ⟨_, κ, hκ, rfl⟩)
    (by
      rintro d x _ _ ⟨κ, hκ, rfl⟩ ⟨κ', hκ', rfl⟩
      rw [lows_injective (hκ.trans hκ'.symm)])
  let y : Simplex k C (0 + 1) := s.1
  choose z hz using fun l => exists_isThrough (b.simplex (levelEdge l)) y
    ((b.last _).trans s.2.1.symm)
  have hP : ∀ l i, (z l).obj i ∈ P := fun l => obj_mem_of_isThrough (y := s) (hz l)
  obtain ⟨g, hg, hg'⟩ := exists_glue hz hP f fun {d} l x hx => by
    obtain ⟨κ, hκ, e⟩ := hf d x
    obtain ⟨h, rfl⟩ := exists_map_levelEdge κ l fun i => hx i _
      (congrArg (fun x : ComposableArrows (Places.{max u v} 0) d => x.obj i) hκ.symm)
    have e' : (position 0 l).comp (chainHom x.1) = (joinLeft 1 0).comp h := by
      rw [← hκ, ← map_joinLeft _ (OrderHom.id (α := Fin (0 + 1)))]
      have e₁ := position_comp_chainHom.{max u v} (l := l) (h := h) rfl
        (OrderHom.id (α := Fin (0 + 1)))
      have e₂ := congrArg (OrderHom.comp · (joinLeft d 0)) e₁
      exact e₂.trans (joinHom_comp_joinLeft h (OrderHom.id (α := Fin (0 + 1))))
    rw [e', e, ← map_map, (hz l).map_left, b.map_castSucc, ← hp]
    exact congrArg Subtype.val (NatTrans.naturality_apply G _ _)
  refine ⟨g, ?_, fun a κ => ?_⟩
  · ext ⟨⟨d⟩⟩ κ
    obtain ⟨κ', hκ, e⟩ := hf d ⟨(lows 0).app (op ⦋d⦌) κ, misses_lows κ⟩
    exact (congrArg (fun φ => φ.app (op ⦋d⦌) ⟨(lows 0).app (op ⦋d⦌) κ, misses_lows κ⟩) hg).trans
      (e.trans (congrArg (G.app (op ⦋d⦌)) (lows_injective hκ)))
  · have hκ : ∀ i, levelOf κ i = levelOf κ 0 ∨ levelOf κ i = levelOf κ 0 + 1 := fun i => by
      have h₁ : levelOf κ 0 ≤ levelOf κ i := ULift.down_le.2
        ((κ.1 : ComposableArrows Level.{max u v} a).monotone (Fin.zero_le i))
      have h₂ : levelOf κ i ≤ levelOf κ (Fin.last a) := ULift.down_le.2
        ((κ.1 : ComposableArrows Level.{max u v} a).monotone (Fin.le_last i))
      have h₃ : levelOf κ (Fin.last a) ≤ levelOf κ 0 + 1 := κ.2
      omega
    obtain ⟨h, hh⟩ := exists_map_levelEdge κ.1 (levelOf κ 0) hκ
    have e := (hz (levelOf κ 0)).map h OrderHom.id
    rw [extendFirst_id, map_self, b.map_extendLast] at e
    rw [hg' (levelOf κ 0) (joinChain κ.1 OrderHom.id) ?_, position_comp_chainHom hh]
    · convert e
      exact Subtype.ext hh.symm
    · intro i l hl
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := join_cases (a := a) (n := 0) i
      · rw [← low_injective ((joinChain_joinLeft κ.1 OrderHom.id j).symm.trans hl)]
        exact hκ j
      · exact (low_ne_high l j (hl.symm.trans (joinChain_joinRight κ.1 OrderHom.id j))).elim

end Places

end FurtherNotions.StableExample
