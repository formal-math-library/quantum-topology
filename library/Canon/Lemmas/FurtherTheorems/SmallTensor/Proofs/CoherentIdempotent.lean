import Canon.Lemmas.FoundationalLemmas.StableSpectra.IdempotentSplitting
import Canon.Lemmas.InfinityCat.CatElements.NerveToggle
import Canon.Lemmas.InfinityCat.NullSplitting
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactObjects

/-!
# Idempotents of retracts

In an infinity-category a retract in the homotopy category comes from a coherent idempotent.  So a
full subcategory in which every coherent idempotent has a colimit is closed under such retracts.

## Main results

* `FurtherTheorems.SmallTensor.exists_idempotent_of_retract`: the idempotent of a retract.
* `FurtherTheorems.SmallTensor.mem_of_retract`: idempotent complete full subcategories.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open FurtherNotions.PerfectStack (nonempty_iso_of_retract)

noncomputable section

namespace FurtherTheorems.SmallTensor

/-- The category of an object with an idempotent and of an object that splits it. -/
structure SplitIdem : Type u where
  /-- Whether the object carries the idempotent. -/
  whole : Bool

namespace SplitIdem

/-- There are one arrow that factors through the splitting and, for the object with the idempotent,
the identity. -/
@[ext]
structure Hom (a b : SplitIdem.{u}) : Type u where
  /-- Whether the arrow is the identity of the object with the idempotent. -/
  one : Bool
  /-- The identity goes from this object to itself. -/
  whole : one = true → a.whole = true ∧ b.whole = true

instance : Category.{u} SplitIdem.{u} where
  Hom := Hom
  id a := ⟨a.whole, fun h => ⟨h, h⟩⟩
  comp f g := ⟨f.one && g.one, fun h => by
    rw [Bool.and_eq_true] at h
    exact ⟨(f.whole h.1).1, (g.whole h.2).2⟩⟩
  id_comp {a b} f := Hom.ext (by
    have := f.whole
    change (a.whole && f.one) = f.one
    grind)
  comp_id {a b} f := Hom.ext (by
    have := f.whole
    change (f.one && b.whole) = f.one
    grind)
  assoc f g h := Hom.ext (Bool.and_assoc _ _ _)

theorem hom_ext {a b : SplitIdem.{u}} {f g : a ⟶ b} (h : f.one = g.one) : f = g :=
  Hom.ext h

/-- The object that splits the idempotent. -/
def IsPart (a : SplitIdem.{u}) : Prop := a.whole = false

theorem one_comp {a b c : SplitIdem.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).one = (f.one && g.one) := rfl

theorem one_eq_false_left {a b : SplitIdem.{u}} (f : a ⟶ b) (ha : IsPart a) : f.one = false :=
  Bool.eq_false_iff.2 fun h => absurd (f.whole h).1 (by rw [ha]; exact Bool.false_ne_true)

theorem one_eq_false_right {a b : SplitIdem.{u}} (f : a ⟶ b) (hb : IsPart b) : f.one = false :=
  Bool.eq_false_iff.2 fun h => absurd (f.whole h).2 (by rw [hb]; exact Bool.false_ne_true)

/-- The arrow through the splitting. -/
def through (a b : SplitIdem.{u}) : a ⟶ b := ⟨false, fun h => absurd h Bool.false_ne_true⟩

theorem isNull_iff {a b : SplitIdem.{u}} (f : a ⟶ b) :
    NullSplit.IsNull IsPart.{u} (Arrow.mk f) ↔ f.one = false := by
  constructor
  · rintro ⟨z, g, h, hz, e⟩
    rw [show f = g ≫ h from e.symm, one_comp, one_eq_false_right g hz, Bool.false_and]
  · intro h
    exact ⟨⟨false⟩, through _ _, through _ _, rfl, hom_ext h.symm⟩

theorem eq_of_isPart {a b : SplitIdem.{u}} (ha : IsPart a) (hb : IsPart b) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact congrArg SplitIdem.mk (Eq.trans ha hb.symm)

theorem splits_isPart : NullSplit.Splits IsPart.{u} where
  eq_id {a b} f ha hb := by
    obtain rfl := eq_of_isPart ha hb
    exact congrArg Arrow.mk (hom_ext ((one_eq_false_left f ha).trans ha.symm))
  eq_of_comp_eq g h g' h' _ _ hz hz' _ := by
    obtain rfl := eq_of_isPart hz hz'
    exact ⟨congrArg Arrow.mk (hom_ext ((one_eq_false_right g hz).trans
      (one_eq_false_right g' hz).symm)), congrArg Arrow.mk (hom_ext
        ((one_eq_false_left h hz).trans (one_eq_false_left h' hz).symm))⟩
  not_isNull_id {a} ha := by
    rw [isNull_iff]
    exact ha
  not_isNull_comp f g _ _ _ hf hg := by
    rw [isNull_iff, Bool.not_eq_false] at *
    rw [one_comp, hf, hg]
    rfl

section Map

variable {n : ℕ} (x : ComposableArrows SplitIdem.{u} n)

open Classical in
/-- The place of an entry of a chain: before, among, or after the objects with the idempotent. -/
def place (k : Fin (n + 1)) : Fin 3 :=
  if IsPart (x.obj k) then if ∃ j, k ≤ j ∧ ¬ IsPart (x.obj j) then 0 else 2 else 1

variable {x}

theorem place_of_not_isPart {k : Fin (n + 1)} (h : ¬ IsPart (x.obj k)) : place x k = 1 :=
  if_neg h

theorem place_of_later {k : Fin (n + 1)} (h : IsPart (x.obj k))
    (h' : ∃ j, k ≤ j ∧ ¬ IsPart (x.obj j)) : place x k = 0 :=
  (if_pos h).trans (if_pos h')

theorem place_of_not_later {k : Fin (n + 1)} (h : IsPart (x.obj k))
    (h' : ¬ ∃ j, k ≤ j ∧ ¬ IsPart (x.obj j)) : place x k = 2 :=
  (if_pos h).trans (if_neg h')

/-- The objects with the idempotent of a free chain are consecutive. -/
theorem not_isPart_of_isFree (hx : NullSplit.IsFree IsPart x) {a c b : Fin (n + 1)} (hac : a ≤ c)
    (hcb : c ≤ b) (ha : ¬ IsPart (x.obj a)) (hb : ¬ IsPart (x.obj b)) : ¬ IsPart (x.obj c) :=
  fun hc => hx a b (hac.trans hcb) ha hb ⟨_, x.map (homOfLE hac), x.map (homOfLE hcb), hc,
    (x.map_comp _ _).symm.trans (congrArg x.map (Subsingleton.elim _ _))⟩

theorem place_mono (hx : NullSplit.IsFree IsPart x) : Monotone (place x) := by
  intro a b hab
  unfold place
  by_cases ha : IsPart (x.obj a)
  · by_cases hb : IsPart (x.obj b)
    · rw [if_pos ha, if_pos hb]
      by_cases hb' : ∃ j, b ≤ j ∧ ¬ IsPart (x.obj j)
      · rw [if_pos hb', if_pos (hb'.imp fun j hj => ⟨hab.trans hj.1, hj.2⟩)]
      · rw [if_neg hb']
        exact Fin.le_last _
    · rw [if_pos ha, if_neg hb, if_pos ⟨b, hab, hb⟩]
      exact Fin.zero_le _
  · by_cases hb : IsPart (x.obj b)
    · rw [if_neg ha, if_pos hb, if_neg]
      · exact Fin.le_last _
      · rintro ⟨j, hj, hj'⟩
        exact not_isPart_of_isFree hx hab hj ha hj' hb
    · rw [if_neg ha, if_neg hb]

end Map

variable {C : SSet.{u}} {x : C _⦋0⦌} {s : C _⦋2⦌}

/-- The simplices of a triangle over an identity that miss its middle vertex are constant. -/
theorem map_eq_of_forall_ne (hs : C.δ 1 s = C.σ 0 x) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋2⦌)
    (hf : ∀ k, f.toOrderHom k ≠ 1) :
    C.map f.op s = C.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x := by
  have h := SimplexCategory.factor_δ_spec f 1 hf
  rw [← h, op_comp, Functor.map_comp_apply]
  change C.map (SimplexCategory.factor_δ f 1).op (C.δ 1 s) = _
  rw [hs]
  change C.map (SimplexCategory.factor_δ f 1).op (C.map (SimplexCategory.σ 0).op x) = _
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g => C.map (Quiver.Hom.op g) x) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The position of a free chain in the triangle. -/
def toTriangle {n : ℕ} {c : ComposableArrows SplitIdem.{u} n} (hc : NullSplit.IsFree IsPart c) :
    ⦋n⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom ⟨place c, place_mono hc⟩

open Classical in
theorem map_toTriangle (hs : C.δ 1 s = C.σ 0 x) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {c : ComposableArrows SplitIdem.{u} n} (hc : NullSplit.IsFree IsPart c)
    {c' : ComposableArrows SplitIdem.{u} m} (hc' : NullSplit.IsFree IsPart c')
    (h : ∀ k, c'.obj k = c.obj (f.toOrderHom k)) :
    C.map (toTriangle hc').op s = C.map (f ≫ toTriangle hc).op s := by
  have hp : ∀ k, ¬ IsPart (c.obj k) → place c k = 1 := fun k hk => if_neg hk
  by_cases hw : ∃ k, ¬ IsPart (c'.obj k)
  · refine congrArg (fun g => C.map (Quiver.Hom.op g) s) ?_
    ext k : 3
    change place c' k = place c (f.toOrderHom k)
    unfold place
    rw [h k]
    by_cases hk : IsPart (c.obj (f.toOrderHom k))
    · rw [if_pos hk, if_pos hk]
      refine if_congr ⟨fun ⟨j, hj, hj'⟩ => ⟨f.toOrderHom j, f.toOrderHom.monotone hj, ?_⟩,
        fun ⟨j, hj, hj'⟩ => ?_⟩ rfl rfl
      · rwa [← h]
      · obtain ⟨l, hl⟩ := hw
        refine ⟨l, le_of_not_ge fun hlk => ?_, hl⟩
        rw [h] at hl
        exact not_isPart_of_isFree hc (f.toOrderHom.monotone hlk) hj hl hj' hk
    · rw [if_neg hk, if_neg hk]
  · push Not at hw
    rw [map_eq_of_forall_ne hs, map_eq_of_forall_ne hs]
    · intro k
      change place c (f.toOrderHom k) ≠ 1
      have hk := hw k
      rw [h] at hk
      unfold place
      rw [if_pos hk]
      split_ifs <;> decide
    · intro k
      change place c' k ≠ 1
      unfold place
      rw [if_pos (hw k)]
      split_ifs <;> decide

/-- The map out of the free chains given by a splitting. -/
def ofTriangle (hs : C.δ 1 s = C.σ 0 x) :
    (NullSplit.free IsPart.{u} : SSet.{u}) ⟶ C where
  app Δ := ↾fun c => C.map (toTriangle (n := Δ.unop.len) c.2).op s
  naturality Δ Δ' φ := by
    ext c
    change C.map (Quiver.Hom.op _) s = C.map φ (C.map (Quiver.Hom.op _) s)
    rw [← Functor.map_comp_apply]
    exact map_toTriangle hs (m := Δ'.unop.len) (n := Δ.unop.len) φ.unop c.2 _ fun k => rfl

/-- The idempotent, as a functor of its shape. -/
def ofIdem : SingleObj (ULift.{u} (ZMod 2)) ⥤ SplitIdem.{u} where
  obj _ := ⟨true⟩
  map m := ⟨decide ((show ULift.{u} (ZMod 2) from m) = 1), fun _ => ⟨rfl, rfl⟩⟩
  map_id _ := hom_ext (by
    change decide ((1 : ULift.{u} (ZMod 2)) = 1) = true
    exact decide_eq_true rfl)
  map_comp f g := hom_ext (by
    change decide ((show ULift.{u} (ZMod 2) from g) * (show ULift.{u} (ZMod 2) from f) = 1) =
      (decide ((show ULift.{u} (ZMod 2) from f) = 1) &&
        decide ((show ULift.{u} (ZMod 2) from g) = 1))
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    revert f g
    decide)

/-- The shape of an idempotent in the nerve. -/
def ofIdemShape : idemShape.{u} ⟶ nerve SplitIdem.{u} where
  app Δ := ↾fun F => (show Fin (Δ.unop.len + 1) ⥤ SingleObj (ULift.{u} (ZMod 2)) from F) ⋙ ofIdem
  naturality _ _ _ := rfl

end SplitIdem

open SplitIdem FoundationalLemmas.StableSpectra

theorem ofIdemShape_idemEdge : ofIdemShape.{u}.app (op ⦋1⦌) idemEdge.edge =
    ComposableArrows.mk₁ (through ⟨true⟩ ⟨true⟩) :=
  ComposableArrows.ext₁ rfl rfl (hom_ext rfl)

/-- **Idempotents of retracts.**  The idempotent of a retract in the homotopy category of an
infinity-category is coherent. -/
theorem exists_idempotent_of_retract {C : SSet.{u}} [Quasicategory C] {x y : C _⦋0⦌}
    (r : Retract (hoObj x) (hoObj y)) :
    ∃ (p : idemShape.{u} ⟶ C) (h : p.app _ idemVertex = y),
      Truncated.HomotopyCategory.homMk ((idemEdge.map p).ofEq h h).toTruncated = r.r ≫ r.i := by
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq r.i
  obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq r.r
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff i q (Edge.id x)).2 (by
    rw [hi, hq]
    exact r.retract.trans (Truncated.HomotopyCategory.homMk_id _).symm)
  have hs : C.δ 1 t.simplex = C.σ 0 x := t.d₁
  obtain ⟨F, hF⟩ := InfinityCat.exists_inner_extension
    (NullSplit.innerAnodyneExtensions_free splits_isPart.{u}) (ofTriangle hs)
  have hv : ∀ {n : ℕ} (c : ComposableArrows SplitIdem.{u} n),
      (∀ a b, ¬ IsPart (c.obj a) → ¬ IsPart (c.obj b) → a = b) → ∀ f : ⦋n⦌ ⟶ ⦋2⦌,
      (∀ k, place c k = f.toOrderHom k) → F.app (op ⦋n⦌) c = C.map f.op t.simplex :=
    fun {n} c hc f hf => by
      have hcf : NullSplit.IsFree IsPart c := fun a b h ha hb => by
        obtain rfl := hc a b ha hb
        rw [NerveChain.arr_self]
        exact splits_isPart.not_isNull_id ha
      have e := congrArg (fun φ => φ.app (op ⦋n⦌) ⟨c, hcf⟩) hF
      refine e.trans ?_
      change C.map (toTriangle hcf).op t.simplex = _
      refine congrArg (fun g => C.map (Quiver.Hom.op g) t.simplex) ?_
      ext k : 3
      exact hf k
  have hp : IsPart (⟨false⟩ : SplitIdem.{u}) := rfl
  have hw : ¬ IsPart (⟨true⟩ : SplitIdem.{u}) := Bool.true_eq_false_eq_False
  have hY : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨true⟩ : SplitIdem.{u})) = y := by
    rw [hv _ (fun a b _ _ => Subsingleton.elim (α := Fin 1) a b)
      (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2) fun k => ?_]
    · rw [op_comp, Functor.map_comp_apply]
      exact (congrArg (C.δ 0) t.d₂).trans i.tgt_eq
    · obtain rfl := Subsingleton.elim (α := Fin 1) k 0
      exact place_of_not_isPart hw
  have hX : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨false⟩ : SplitIdem.{u})) = x := by
    rw [hv _ (fun a b _ _ => Subsingleton.elim (α := Fin 1) a b)
      (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0) fun k => ?_]
    · rw [op_comp, Functor.map_comp_apply]
      exact (congrArg (C.δ 0) t.d₀).trans q.tgt_eq
    · obtain rfl := Subsingleton.elim (α := Fin 1) k 0
      exact place_of_not_later hp fun ⟨j, _, hj⟩ => hj hp
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (through ⟨true⟩ ⟨false⟩)
    (through ⟨false⟩ (⟨true⟩ : SplitIdem.{u})) (through _ _)).2 rfl
  refine ⟨ofIdemShape ≫ F, hY, ?_⟩
  rw [← hi, ← hq]
  refine ((TwoCells.nonempty_compStruct_iff q i _).1 ⟨(s.map F).ofEq ?_ ?_ ?_⟩).symm
  · refine (hv _ (fun a b ha hb => ?_) (SimplexCategory.δ 0) fun k => ?_).trans t.d₀
    · have h₁ : ∀ a : Fin 2, ¬ IsPart ((ComposableArrows.mk₁ (through ⟨true⟩
          (⟨false⟩ : SplitIdem.{u}))).obj a) → a = 0 := fun a ha => by
        fin_cases a
        · rfl
        · exact absurd hp ha
      rw [h₁ a ha, h₁ b hb]
    · fin_cases k
      · exact place_of_not_isPart hw
      · exact place_of_not_later hp fun ⟨j, hj, hj'⟩ => by
          obtain rfl : j = 1 := le_antisymm (Fin.le_last _) hj
          exact hj' hp
  · refine (hv _ (fun a b ha hb => ?_) (SimplexCategory.δ 2) fun k => ?_).trans t.d₂
    · have h₁ : ∀ a : Fin 2, ¬ IsPart ((ComposableArrows.mk₁ (through ⟨false⟩
          (⟨true⟩ : SplitIdem.{u}))).obj a) → a = 1 := fun a ha => by
        fin_cases a
        · exact absurd hp ha
        · rfl
      rw [h₁ a ha, h₁ b hb]
    · fin_cases k
      · exact place_of_later hp ⟨1, Fin.zero_le _, hw⟩
      · exact place_of_not_isPart hw
  · exact congrArg (F.app (op ⦋1⦌)) ofIdemShape_idemEdge.symm

/-- **A full subcategory in which coherent idempotents have colimits is closed under retracts.** -/
theorem mem_of_retract {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}
    (hP : SSet.IsIdempotentComplete (InfinityCat.fullSubcomplex C P : SSet.{u}))
    (hPi : ∀ a b, C.VertexIso a b → a ∈ P → b ∈ P) {x y : C _⦋0⦌} (r : Retract (hoObj x) (hoObj y))
    (hy : y ∈ P) : x ∈ P := by
  obtain ⟨p, rfl, hp⟩ := exists_idempotent_of_retract r
  let p' : idemShape.{u} ⟶ (InfinityCat.fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift p (range_le_fullSubcomplex _ fun v => by
      obtain rfl : v = idemVertex := nerveEquiv.injective (Subsingleton.elim (α := Unit) _ _)
      exact hy)
  have hp' : p' ≫ (InfinityCat.fullSubcomplex C P).ι = p := Subcomplex.lift_ι _ _
  obtain ⟨c, hc⟩ := hP p'
  have hs := exists_retract_comp_eq_idempotent (isColimitCocone_of_sset hc)
  rw [ι₀_coconeCylinder] at hs
  obtain ⟨s, hs⟩ := hs
  let Φ := Truncated.mapHomotopyCategory ((truncation 2).map (InfinityCat.fullSubcomplex C P).ι)
  let s' := s.map Φ
  have hs' : s'.r ≫ s'.i = r.r ≫ r.i := by
    refine (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hs).trans ?_)
    exact (Truncated.mapHomotopyCategory_homMk _ _).trans hp
  exact hPi (coconeApex c).1 x (nonempty_iso_of_retract s' r hs')
    ((vertex_mem_fullSubcomplex_iff _).1 (coconeApex c).2)

end FurtherTheorems.SmallTensor
