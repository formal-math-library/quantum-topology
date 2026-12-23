/-
Isotopic layered A2 webs have equal morphisms in a linear category with tangles and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersExchange
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersTurn

/-!
# Isotopic layered webs have equal morphisms

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.iso_run`: isotopic lists of layers have equal morphisms.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective.WebFunctor

variable {a b m s t : List Bool}
variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- The morphism of one layer. -/
theorem single_run (k : Kind) {i : ℕ} (hi : a.length = i) (hs : s = a ++ k.cod ++ b)
    (ht : t = a ++ k.dom ++ b) : F.run [(i, k)] t s = F.lay k a b hs ht := by
  subst hi hs ht
  rw [cons_run F (act_append a b k), nil_run, Category.id_comp, layer_eq]

/-- The morphism of a list of layers with a first layer at its place. -/
theorem cons_eq_run (k : Kind) {i : ℕ} (l : List Layer) (hi : a.length = i)
    (hm : m = a ++ k.cod ++ b) (ht : t = a ++ k.dom ++ b) :
    F.run ((i, k) :: l) t s = F.run l m s ≫ F.lay k a b hm ht := by
  subst hi hm ht
  rw [cons_run F (act_append a b k), layer_eq]

/-- The word above a list of layers with a first layer at its place. -/
theorem exec_cons_eq (k : Kind) {i : ℕ} (l : List Layer) (hi : a.length = i)
    (ht : t = a ++ k.dom ++ b) : exec t ((i, k) :: l) = exec (a ++ k.cod ++ b) l := by
  subst hi ht
  rw [exec_cons, act_append, Option.bind_some]

/-- Elementary isotopies keep the morphism. -/
theorem move_run {l l' : List Layer} (h : Move t l l') (hl : exec t l = some s) :
    F.run l t s = F.run l' t s := by
  obtain ⟨r, hr, hl'⟩ := h.exec_eq
  obtain rfl := Option.some.inj (hr.symm.trans hl)
  clear hl
  cases h with
  | exchange u m v j k =>
    have e₁ : u ++ j.dom ++ m ++ k.dom ++ v = u ++ j.dom ++ (m ++ k.dom ++ v) := by simp
    have e₂ : u ++ j.cod ++ (m ++ k.dom ++ v) = u ++ j.cod ++ m ++ k.dom ++ v := by simp
    have e₃ : u ++ j.cod ++ m ++ k.cod ++ v = u ++ j.cod ++ (m ++ k.cod ++ v) := by simp
    have e₄ : u ++ j.dom ++ m ++ k.cod ++ v = u ++ j.dom ++ (m ++ k.cod ++ v) := by simp
    rw [exec_cons_eq j _ rfl e₁, exec_cons_eq k _ (by simp [Nat.add_assoc]) e₂, exec_nil] at hr
    obtain rfl := Option.some.inj hr
    rw [F.cons_eq_run j _ rfl rfl e₁, F.single_run k (by simp [Nat.add_assoc]) rfl e₂,
      F.cons_eq_run k _ (by simp [Nat.add_assoc]) rfl rfl, F.single_run j rfl e₃ e₄]
    exact (F.lay_exchange j k u m v e₃ rfl e₄ rfl e₂ rfl rfl e₁).symm
  | zigLeft u v x =>
    obtain rfl := Option.some.inj hl'
    have e₁ : u ++ [x] ++ v = u ++ [x] ++ (Kind.cup (!x)).dom ++ v := by simp [Kind.dom]
    have e₂ : u ++ [x] ++ (Kind.cup (!x)).cod ++ v = u ++ (Kind.cap x).dom ++ (x :: v) := by
      simp [Kind.dom, Kind.cod]
    have e₃ : u ++ [x] ++ v = u ++ (Kind.cap x).cod ++ (x :: v) := by simp [Kind.cod]
    rw [F.cons_eq_run _ _ (by simp) rfl e₁, F.single_run _ rfl e₃ e₂, nil_run]
    refine (F.map_comp _ _).symm.trans ((congrArg F.map (put_cupOf_capOf x rfl rfl)).trans ?_)
    exact F.map_id _
  | zigRight u v x =>
    obtain rfl := Option.some.inj hl'
    have e₁ : u ++ [x] ++ v = u ++ (Kind.cup x).dom ++ (x :: v) := by simp [Kind.dom]
    have e₂ : u ++ (Kind.cup x).cod ++ (x :: v) = u ++ [x] ++ (Kind.cap (!x)).dom ++ v := by
      simp [Kind.dom, Kind.cod]
    have e₃ : u ++ [x] ++ v = u ++ [x] ++ (Kind.cap (!x)).cod ++ v := by simp [Kind.cod]
    rw [F.cons_eq_run _ _ rfl rfl e₁, F.single_run _ (by simp) e₃ e₂, nil_run]
    refine (F.map_comp _ _).symm.trans ((congrArg F.map (put_cupOf_capOf' x rfl rfl)).trans ?_)
    exact F.map_id _
  | turn u v x =>
    have e₁ : u ++ v = u ++ (Kind.vert x).dom ++ v := by simp [Kind.dom]
    have e₂ : u ++ v = u ++ (Kind.cup (!x)).dom ++ v := by simp [Kind.dom]
    have e₃ : u ++ (Kind.cup (!x)).cod ++ v = u ++ [!x] ++ (Kind.vert x).dom ++ (x :: v) := by
      simp [Kind.dom, Kind.cod]
    have e₄ : u ++ [!x] ++ (Kind.vert x).cod ++ (x :: v) =
        u ++ (Kind.cap (!x)).dom ++ ([x, x, x] ++ v) := by simp [Kind.dom, Kind.cod]
    have e₅ : u ++ (Kind.vert x).cod ++ v = u ++ (Kind.cap (!x)).cod ++ ([x, x, x] ++ v) := by
      simp [Kind.cod]
    rw [exec_cons_eq _ _ rfl e₁, exec_nil] at hl'
    obtain rfl := Option.some.inj hl'
    rw [F.single_run _ rfl rfl e₁, F.cons_eq_run _ _ rfl rfl e₂,
      F.cons_eq_run _ _ (by simp) rfl e₃, F.single_run _ rfl e₅ e₄, Category.assoc]
    exact F.lay_turn u v x rfl (by simp [Kind.cod]) (by simp [Kind.cod]) rfl

/-- **Isotopic layered webs have equal morphisms.** -/
theorem iso_run {l l' : List Layer} (h : Iso t l l') (hl : exec t l = some s) :
    F.run l t s = F.run l' t s := by
  induction h with
  | refl => rfl
  | symm h ih => exact (ih (h.exec_eq.trans hl)).symm
  | trans h _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ (h.exec_eq.symm.trans hl))
  | @move m q a b q' hq hm =>
    obtain ⟨r, ha, hb⟩ := hm.exec_eq
    have hqa : exec t (q ++ a) = some r := by rw [exec_append, hq]; exact ha
    have hqb : exec t (q ++ b) = some r := by rw [exec_append, hq]; exact hb
    rw [append_run F hqa, append_run F hqb, append_run F hq, append_run F hq, F.move_run hm ha]

end FurtherTheorems.SLnInjective.WebFunctor
