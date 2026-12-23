/-
The homotopy colimit of a diagram of the shape of a span one of whose ends is a point.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimSuspension
import Canon.Lemmas.Topology.MappingCone
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopy colimits over a span with a one-point end: mapping cones

Let `a₀`, `b₀` and `b₁` be three different objects of a category such that the morphisms with
source `a₀` are the identity, one morphism `f₀ : a₀ ⟶ b₀` and one morphism `f₁ : a₀ ⟶ b₁`, and
the morphisms with source `b₀` or `b₁` are identities. Let a homotopy coherent diagram of
pointed spaces have a space with at most one point at `b₁`. Its homotopy colimit is then the
reduced mapping cone of the map `f` of the morphism `f₀`: the space at `b₀`, with the reduced
cone on the space at `a₀` attached along `f`. The cone is the image of the cylinder
`HomotopyCoherentDiagram.Hocolim.fromCylinder`, whose end `0` is attached by `f` and whose end
`1` is the cone point.

## Main results

* `HomotopyCoherentDiagram.Hocolim.map_eq_of_path_span`: every sequence of composable morphisms
  from `a₀` to `b₀` has the map `f`.
* `HomotopyCoherentDiagram.Hocolim.exists_continuous_of_span`: the maps out of the homotopy
  colimit, from a map on the space at `b₀` and a map on the cylinder over the space at `a₀`.
* `HomotopyCoherentDiagram.Hocolim.eq_pt_or_exists_of_span`: the points of the homotopy colimit.
* `HomotopyCoherentDiagram.Hocolim.exists_homeomorph_mappingCone`: the homeomorphism of the
  homotopy colimit with the reduced mapping cone `Topology.MappingCone` of `f`.
* `HomotopyCoherentDiagram.Hocolim.exists_contraction_of_span`: if `f` has a homotopy inverse
  `g` such that `f ∘ g` and `g ∘ f` are homotopic to the identities through maps that commute
  with `f`, the homotopy colimit can be contracted to its base point.
-/

universe v u w w'

open CategoryTheory unitInterval

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt) {a₀ b₀ b₁ : C}

section Shape

variable {f₀ : a₀ ⟶ b₀} {f₁ : a₀ ⟶ b₁}
  (ha₀ : ∀ {y : C} (f : a₀ ⟶ y), (∃ h : a₀ = y, f = eqToHom h) ∨
    (∃ h : b₀ = y, f = f₀ ≫ eqToHom h) ∨ ∃ h : b₁ = y, f = f₁ ≫ eqToHom h)
  (hb₀ : ∀ {y : C} (f : b₀ ⟶ y), ∃ h : b₀ = y, f = eqToHom h)
  (hb₁ : ∀ {y : C} (f : b₁ ⟶ y), ∃ h : b₁ = y, f = eqToHom h)

include ha₀ hb₀ hb₁

/-- A sequence of non-identity morphisms from the apex of the span to itself is empty. -/
theorem length_eq_zero_of_noIdentity_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁)
    (p : Quiver.Path a₀ a₀) (hp : Burnside.NoIdentity p) : p.length = 0 := by
  cases p with
  | nil => rfl
  | @cons y' _ p' e =>
    exfalso
    rw [Burnside.noIdentity_cons] at hp
    rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ p' with h | h | h
    · subst h
      rcases ha₀ e with ⟨h', he⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hp.2 h' he
      · exact hab₀ h'.symm
      · exact hab₁ h'.symm
    · subst h
      exact hab₀ (hb₀ e).1.symm
    · subst h
      exact hab₁ (hb₁ e).1.symm

/-- A sequence of non-identity morphisms from the apex of the span to the end `b₀` is the
morphism `f₀` alone. -/
theorem eq_toPath_of_noIdentity_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (p : Quiver.Path a₀ b₀) (hp : Burnside.NoIdentity p) : p = f₀.toPath := by
  cases p with
  | nil => exact absurd rfl hab₀
  | @cons y' _ p' e =>
    rw [Burnside.noIdentity_cons] at hp
    rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ p' with h | h | h
    · subst h
      have h0 := length_eq_zero_of_noIdentity_span ha₀ hb₀ hb₁ hab₀ hab₁ p' hp.1
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p' h0
      rcases ha₀ e with ⟨h', -⟩ | ⟨h', he⟩ | ⟨h', -⟩
      · exact absurd h' hab₀
      · rw [eqToHom_refl, Category.comp_id] at he
        rw [he]
        rfl
      · exact absurd h' (Ne.symm hb)
    · subst h
      obtain ⟨h', he⟩ := hb₀ e
      exact absurd he (hp.2 h')
    · subst h
      exact absurd (hb₁ e).1.symm hb

/-- Every sequence of composable morphisms from the apex of the span to the end `b₀` has the
map of the morphism `f₀`. -/
theorem map_eq_of_path_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (p : Quiver.Path a₀ b₀) (t : Fin (p.length - 1) → unitInterval) (a : X a₀) :
    F.map p (t, a) = F.map f₀.toPath (fun _ => 0, a) := by
  suffices key : ∀ (n : ℕ) (p : Quiver.Path a₀ b₀), p.length = n →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X a₀),
        F.map p (t, a) = F.map f₀.toPath (fun _ => 0, a) from key _ p rfl t a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn t a
    by_cases hp : Burnside.NoIdentity p
    · obtain rfl := eq_toPath_of_noIdentity_span ha₀ hb₀ hb₁ hab₀ hab₁ hb p hp
      congr 2
      funext j
      exact j.elim0
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, F.map_id_first]
        exact ih q₁.length (by omega) q₁ rfl _ a
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          exact (F.map_id_last p₁ t' a).trans (ih p₁.length (by omega) p₁ rfl _ a)
        · rw [F.map_id_middle p₁ q₁ t' a h1 h2]
          exact ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁)
            rfl _ a

end Shape

section Lift

variable [DecidableEq C] (a₀ b₀ b₁) {Z : Type w'} (z₀ : Z) (h : X a₀ × unitInterval → Z)
  (k : X b₀ → Z)

/-- The function on the pieces of the homotopy colimit over the span given by a point `z₀`, a
function `h` on the cylinder over the space at the apex `a₀` and a function `k` on the space at
the end `b₀`: a point of a piece of a sequence that starts at `a₀` goes to the value of `h` at
the point of the cylinder over it with the coordinate of the sequence, a point of a piece of a
sequence that starts at `b₀` goes to its value under `k`, and the other pieces go to `z₀`. -/
noncomputable def coneCell ⦃x y : C⦄ (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X x) : Z :=
  if hx : x = a₀ then h (cast (congrArg X hx) a, spanCoord b₀ b₁ p (extendSeq t))
  else if hx' : x = b₀ then k (cast (congrArg X hx') a)
  else z₀

omit [∀ c, TopologicalSpace (X c)] in
/-- On the piece of a sequence that starts at the apex `a₀`, the function is `h` at the point of the
cylinder with the coordinate of the sequence. -/
theorem coneCell_apex {y : C} (p : Quiver.Path a₀ y) (t : ℕ → unitInterval) (a : X a₀) :
    coneCell a₀ b₀ b₁ z₀ h k p (fun j => t j) a = h (a, spanCoord b₀ b₁ p t) :=
  (dif_pos rfl).trans (congrArg (fun s => h (a, s))
    (spanCoord_congr (weight_congr _ p fun _ hj => extendSeq_restrict t hj)
      (weight_congr _ p fun _ hj => extendSeq_restrict t hj)))

omit [∀ c, TopologicalSpace (X c)] in
/-- On the piece of a sequence that starts at the end `b₀`, different from the apex, the function is
`k`. -/
theorem coneCell_end (hab₀ : a₀ ≠ b₀) {y : C} (p : Quiver.Path b₀ y)
    (t : Fin p.length → unitInterval) (a : X b₀) :
    coneCell a₀ b₀ b₁ z₀ h k p t a = k a :=
  (dif_neg (Ne.symm hab₀)).trans (dif_pos rfl)

omit [∀ c, TopologicalSpace (X c)] in
/-- On the piece of a sequence that starts neither at `a₀` nor at `b₀`, the function is constant
with the value `z₀`. -/
theorem coneCell_of_ne {x y : C} (hx : x ≠ a₀) (hx' : x ≠ b₀) (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    coneCell a₀ b₀ b₁ z₀ h k p t a = z₀ :=
  (dif_neg hx).trans (dif_neg hx')

omit [∀ c, TopologicalSpace (X c)] in
/-- Away from the apex, the function on a piece does not depend on the sequence or on the
parameters. -/
theorem coneCell_congr {x y y' : C} (hx : x ≠ a₀) (p : Quiver.Path x y) (p' : Quiver.Path x y')
    (t : Fin p.length → unitInterval) (t' : Fin p'.length → unitInterval) (a : X x) :
    coneCell a₀ b₀ b₁ z₀ h k p t a = coneCell a₀ b₀ b₁ z₀ h k p' t' a := by
  by_cases hx' : x = b₀
  · exact (dif_neg hx).trans ((dif_pos hx').trans ((dif_neg hx).trans (dif_pos hx')).symm)
  · exact (coneCell_of_ne a₀ b₀ b₁ z₀ h k hx hx' p t a).trans
      (coneCell_of_ne a₀ b₀ b₁ z₀ h k hx hx' p' t' a).symm

variable {a₀ b₀ b₁}
  {f₀ : a₀ ⟶ b₀} {f₁ : a₀ ⟶ b₁}
  (ha₀ : ∀ {y : C} (f : a₀ ⟶ y), (∃ h : a₀ = y, f = eqToHom h) ∨
    (∃ h : b₀ = y, f = f₀ ≫ eqToHom h) ∨ ∃ h : b₁ = y, f = f₁ ≫ eqToHom h)
  (hb₀ : ∀ {y : C} (f : b₀ ⟶ y), ∃ h : b₀ = y, f = eqToHom h)
  (hb₁ : ∀ {y : C} (f : b₁ ⟶ y), ∃ h : b₁ = y, f = eqToHom h)

include ha₀ hb₀ hb₁ in
/-- The function on the pieces respects the identifications of the homotopy colimit, if `h` at
the end `0` of the cylinder is `k` after the map of `f₀`, and `h` at the end `1` of the
cylinder, `h` over the base point and `k` at the base point are `z₀`. -/
theorem coneCell_rel (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → c ≠ b₀ → Subsingleton (X c))
    (h0 : ∀ a, h (a, 0) = k (F.map f₀.toPath (fun _ => 0, a))) (h1 : ∀ a, h (a, 1) = z₀)
    (hpt : ∀ s, h (pt a₀, s) = z₀) (kpt : k (pt b₀) = z₀) (c c' : HocolimCells X)
    (hc : HocolimRel F c c') :
    cellsLift z₀ (coneCell a₀ b₀ b₁ z₀ h k) c = cellsLift z₀ (coneCell a₀ b₀ b₁ z₀ h k) c' := by
  have hS₀ : ∀ {x y : C}, (x ⟶ y) → x = b₀ → y = b₀ := fun f hx => by
    subst hx
    exact (hb₀ f).1.symm
  have hS₁ : ∀ {x y : C}, (x ⟶ y) → x = b₁ → y = b₁ := fun f hx => by
    subst hx
    exact (hb₁ f).1.symm
  refine cellsLift_eq_of_hocolimRel F _ _ ?_ ?_ ?_ ?_ ?_ ?_ c c' hc
  · intro x y q t a
    by_cases hx : x = a₀
    · subst hx
      rw [coneCell_apex, coneCell_apex x b₀ b₁ z₀ h k q (fun j => skip 0 t j),
        spanCoord_congr (weight_id_first (· = b₀) hab₀ q t) (weight_id_first (· = b₁) hab₁ q t)]
    · exact coneCell_congr a₀ b₀ b₁ z₀ h k hx _ _ _ _ a
  · intro w x y z p f q t a
    by_cases hw : w = a₀
    · subst hw
      rw [coneCell_apex, coneCell_apex w b₀ b₁ z₀ h k _ (fun j => merge p.length t j),
        spanCoord_congr (weight_id_later (· = b₀) p f q t) (weight_id_later (· = b₁) p f q t)]
    · exact coneCell_congr a₀ b₀ b₁ z₀ h k hw _ _ _ _ a
  · intro w x y z p f q t a ht
    by_cases hw : w = a₀
    · subst hw
      rw [coneCell_apex]
      rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ (p.cons f) with hy | hy | hy
      · subst hy
        rw [map_eq_cast_of_path_span F ha₀ hb₀ hb₁ hab₀ hab₁ (p.cons f) rfl,
          coneCell_apex w b₀ b₁ z₀ h k q (fun j => t (p.length + 1 + j))]
        refine congrArg (fun s => h (a, s)) (spanCoord_congr ?_ ?_)
        · rw [weight_comp, weight_eq_one_of_not (· = b₀) hS₀ (p.cons f) hab₀ t, one_mul]
          rfl
        · rw [weight_comp, weight_eq_one_of_not (· = b₁) hS₁ (p.cons f) hab₁ t, one_mul]
          rfl
      · subst hy
        have hz : b₀ = z := eq_of_path_of_forall_eqToHom hb₀ q
        rw [coneCell_end w b₀ b₁ z₀ h k hab₀, map_eq_of_path_span F ha₀ hb₀ hb₁ hab₀ hab₁ hb,
          ← h0, spanCoord_eq_zero (weight_eq_zero (· = b₀) p f q t rfl ht)
            (weight_eq_one_of_not (· = b₁) hS₁ _ (fun h => hb (hz.trans h)) t)]
      · subst hy
        have hz : b₁ = z := eq_of_path_of_forall_eqToHom hb₁ q
        rw [coneCell_of_ne w b₀ b₁ z₀ h k (Ne.symm hab₁) (Ne.symm hb),
          spanCoord_eq_one (weight_eq_one_of_not (· = b₀) hS₀ _ (fun h => hb (hz.trans h).symm) t)
            (weight_eq_zero (· = b₁) p f q t rfl ht), h1]
    · by_cases hw' : w = b₀
      · subst hw'
        have hy : w = y := eq_of_path_of_forall_eqToHom hb₀ (p.cons f)
        subst hy
        rw [map_eq_cast_of_forall_eqToHom F hb₀ (p.cons f) rfl]
        exact coneCell_congr a₀ w b₁ z₀ h k hw _ _ _ _ a
      · have ha : a = pt w := (hX w hw hw').elim _ _
        subst ha
        rw [coneCell_of_ne a₀ b₀ b₁ z₀ h k hw hw', F.map_base]
        by_cases hy : y = a₀
        · subst hy
          obtain ⟨t', ht'⟩ := exists_eq_restrict fun j : Fin q.length => t (p.length + 1 + j)
          rw [ht', coneCell_apex, hpt]
        · by_cases hy' : y = b₀
          · subst hy'
            rw [coneCell_end a₀ y b₁ z₀ h k (fun h => hy h.symm), kpt]
          · rw [coneCell_of_ne a₀ b₀ b₁ z₀ h k hy hy']
  · intro w x y z z' p f g q t a ht
    by_cases hw : w = a₀
    · subst hw
      rw [coneCell_apex, coneCell_apex w b₀ b₁ z₀ h k _ (fun j => skip p.length t j),
        spanCoord_congr (weight_one (· = b₀) p f g q t ht) (weight_one (· = b₁) p f g q t ht)]
    · exact coneCell_congr a₀ b₀ b₁ z₀ h k hw _ _ _ _ a
  · intro x y z p f t a ht
    by_cases hx : x = a₀
    · subst hx
      rw [coneCell_apex, coneCell_apex,
        spanCoord_congr (weight_one_last (· = b₀) p f t ht) (weight_one_last (· = b₁) p f t ht)]
    · exact coneCell_congr a₀ b₀ b₁ z₀ h k hx _ _ _ _ a
  · intro x y p t
    by_cases hx : x = a₀
    · subst hx
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      rw [coneCell_apex, hpt]
    · by_cases hx' : x = b₀
      · subst hx'
        rw [coneCell_end a₀ x b₁ z₀ h k (fun h => hx h.symm), kpt]
      · exact coneCell_of_ne a₀ b₀ b₁ z₀ h k hx hx' p t _

variable (a₀ b₀ b₁) in
/-- The function on the pieces is continuous on every piece, if `h` and `k` are continuous. -/
theorem continuous_coneCell [TopologicalSpace Z] (hh : Continuous h) (hk : Continuous k)
    ⦃x y : C⦄ (p : Quiver.Path x y) :
    Continuous fun q : (Fin p.length → unitInterval) × X x =>
      coneCell a₀ b₀ b₁ z₀ h k p q.1 q.2 := by
  by_cases hx : x = a₀
  · subst hx
    have hc : Continuous fun q : (Fin p.length → unitInterval) × X x =>
        spanCoord b₀ b₁ p (extendSeq q.1) :=
      (continuous_spanCoord b₀ b₁ p).comp (continuous_extendSeq.comp continuous_fst)
    have he : (fun q : (Fin p.length → unitInterval) × X x =>
        coneCell x b₀ b₁ z₀ h k p q.1 q.2) =
          fun q => h (q.2, spanCoord b₀ b₁ p (extendSeq q.1)) :=
      funext fun q => dif_pos rfl
    rw [he]
    exact hh.comp (continuous_snd.prodMk hc)
  · by_cases hx' : x = b₀
    · subst hx'
      have he : (fun q : (Fin p.length → unitInterval) × X x =>
          coneCell a₀ x b₁ z₀ h k p q.1 q.2) = fun q => k q.2 :=
        funext fun q => (dif_neg hx).trans (dif_pos rfl)
      rw [he]
      exact hk.comp continuous_snd
    · have he : (fun q : (Fin p.length → unitInterval) × X x =>
          coneCell a₀ b₀ b₁ z₀ h k p q.1 q.2) = fun _ => z₀ :=
        funext fun q => (dif_neg hx).trans (dif_neg hx')
      rw [he]
      exact continuous_const

end Lift

section Ends

variable (f₀ : a₀ ⟶ b₀) (f₁ : a₀ ⟶ b₁)

/-- The end `0` of the cylinder over the space at the apex is attached to the space at `b₀` by
the map of `f₀`. -/
theorem fromCylinder_zero (a : X a₀) :
    fromCylinder F f₀ f₁ (a, 0) =
      mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0)
        (F.map f₀.toPath (fun _ => 0, a)) := by
  have h0 : lowerParam 0 = 0 :=
    Subtype.ext ((coe_lowerParam_of_le (by norm_num)).trans (by norm_num))
  rw [fromCylinder_of_le F f₀ f₁ a (by norm_num), h0]
  refine (mk_zero F Quiver.Path.nil f₀ Quiver.Path.nil (fun _ => 0) a rfl).trans ?_
  congr 1
  exact funext fun j => j.elim0

/-- The end `1` of the cylinder over the space at the apex is the base point, if the space at
`b₁` has at most one point. -/
theorem fromCylinder_one [Subsingleton (X b₁)] (a : X a₀) :
    fromCylinder F f₀ f₁ (a, 1) = (Hocolim F).pt := by
  have h0 : upperParam 1 = 0 :=
    Subtype.ext ((coe_upperParam_of_ge (by norm_num)).trans (by norm_num))
  rw [fromCylinder_of_ge F f₀ f₁ a (by norm_num), h0]
  have h := mk_zero F Quiver.Path.nil f₁ Quiver.Path.nil (fun _ => 0) a rfl
  rw [Subsingleton.elim (F.map (Quiver.Path.nil.cons f₁) (fun j => (0 : unitInterval), a))
    (pt b₁)] at h
  exact h.trans (mk_base F _ _)

/-- The cylinder over the base point of the space at the apex is the base point. -/
theorem fromCylinder_base (s : unitInterval) :
    fromCylinder F f₀ f₁ (pt a₀, s) = (Hocolim F).pt := by
  rw [fromCylinder]
  split_ifs
  · exact mk_base F _ _
  · exact mk_base F _ _

end Ends

section Main

variable (f₀ : a₀ ⟶ b₀) (f₁ : a₀ ⟶ b₁)
  (ha₀ : ∀ {y : C} (f : a₀ ⟶ y), (∃ h : a₀ = y, f = eqToHom h) ∨
    (∃ h : b₀ = y, f = f₀ ≫ eqToHom h) ∨ ∃ h : b₁ = y, f = f₁ ≫ eqToHom h)
  (hb₀ : ∀ {y : C} (f : b₀ ⟶ y), ∃ h : b₀ = y, f = eqToHom h)
  (hb₁ : ∀ {y : C} (f : b₁ ⟶ y), ∃ h : b₁ = y, f = eqToHom h)

include ha₀ hb₀ hb₁ in
/-- **Maps out of the homotopy colimit over a span with a one-point end.** A point `z₀`, a map
`k` on the space at the end `b₀` and a map `h` on the cylinder over the space at the apex
`a₀` give a map on the homotopy colimit, if `h` at the end `0` of the cylinder is `k` after the
map of `f₀`, and `h` at the end `1` of the cylinder, `h` over the base point and `k` at the
base point are `z₀`. -/
theorem exists_continuous_of_span {Z : Type w'} [TopologicalSpace Z] (hab₀ : a₀ ≠ b₀)
    (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁) (hX : ∀ c, c ≠ a₀ → c ≠ b₀ → Subsingleton (X c)) (z₀ : Z)
    (h : C(X a₀ × unitInterval, Z)) (k : C(X b₀, Z))
    (h0 : ∀ a, h (a, 0) = k (F.map f₀.toPath (fun _ => 0, a))) (h1 : ∀ a, h (a, 1) = z₀)
    (hpt : ∀ s, h (pt a₀, s) = z₀) (kpt : k (pt b₀) = z₀) :
    ∃ Φ : C((Hocolim F).right, Z), Φ (Hocolim F).pt = z₀ ∧
      (∀ y : X b₀, Φ (mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) y) = k y) ∧
      ∀ q : X a₀ × unitInterval, Φ (fromCylinder F f₀ f₁ q) = h q := by
  classical
  refine ⟨⟨lift F z₀ (coneCell a₀ b₀ b₁ z₀ h k)
      (coneCell_rel F z₀ h k ha₀ hb₀ hb₁ hab₀ hab₁ hb hX h0 h1 hpt kpt),
    continuous_lift F _ _ _ (continuous_coneCell a₀ b₀ b₁ z₀ h k h.continuous k.continuous)⟩,
    rfl, fun y => coneCell_end a₀ b₀ b₁ z₀ h k hab₀ _ _ y, ?_⟩
  rintro ⟨a, s⟩
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [fromCylinder_of_le F f₀ f₁ a hs]
    refine (coneCell_apex a₀ b₀ b₁ z₀ h k f₀.toPath (fun _ => lowerParam s) a).trans ?_
    refine congrArg (fun r => h (a, r)) (Subtype.ext ?_)
    change ((weight (· = b₀) f₀.toPath (fun _ => lowerParam s) : ℝ) + 1 -
      weight (· = b₁) f₀.toPath (fun _ => lowerParam s)) / 2 = s
    rw [weight_toPath_of_pos (· = b₀) f₀ _ rfl, weight_toPath_of_neg (· = b₁) f₀ _ hb,
      coe_lowerParam_of_le hs]
    norm_num
  · have hs' : 1 / 2 ≤ (s : ℝ) := (not_le.1 hs).le
    rw [fromCylinder_of_ge F f₀ f₁ a hs']
    refine (coneCell_apex a₀ b₀ b₁ z₀ h k f₁.toPath (fun _ => upperParam s) a).trans ?_
    refine congrArg (fun r => h (a, r)) (Subtype.ext ?_)
    change ((weight (· = b₀) f₁.toPath (fun _ => upperParam s) : ℝ) + 1 -
      weight (· = b₁) f₁.toPath (fun _ => upperParam s)) / 2 = s
    rw [weight_toPath_of_neg (· = b₀) f₁ _ (Ne.symm hb),
      weight_toPath_of_pos (· = b₁) f₁ _ rfl, coe_upperParam_of_ge hs']
    norm_num

include ha₀ hb₀ hb₁ in
/-- **The points of the homotopy colimit over a span with a one-point end.** Every point is the
base point, a point of the space at the end `b₀`, or a point of the cylinder over the space at
the apex. -/
theorem eq_pt_or_exists_of_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → c ≠ b₀ → Subsingleton (X c)) (z : (Hocolim F).right) :
    z = (Hocolim F).pt ∨
      (∃ y : X b₀, z = mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) y) ∨
      ∃ q : X a₀ × unitInterval, z = fromCylinder F f₀ f₁ q := by
  rcases exists_noIdentity F z with rfl | ⟨x, y, p, t, a, hp, rfl⟩
  · exact Or.inl rfl
  · by_cases hx : a₀ = x
    · subst hx
      obtain ⟨s, hs⟩ := exists_fromCylinder_eq_mk F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ p hp t a
      exact Or.inr (Or.inr ⟨(a, s), hs.symm⟩)
    · by_cases hx' : b₀ = x
      · subst hx'
        exact Or.inr (Or.inl ⟨a, mk_eq_mk_nil_of_forall_eqToHom F hb₀ p t a⟩)
      · have ha : a = pt x := (hX x (Ne.symm hx) (Ne.symm hx')).elim _ _
        subst ha
        exact Or.inl (mk_base F p t)

include ha₀ hb₀ hb₁ in
/-- **The homotopy colimit over a span with a one-point end is a reduced mapping cone.** Let
`a₀`, `b₀`, `b₁` be three different objects of a category such that every morphism with source
`a₀` is an identity, the morphism `f₀ : a₀ ⟶ b₀` or the morphism `f₁ : a₀ ⟶ b₁`, and every
morphism with source `b₀` or `b₁` is an identity. Let `F` be a homotopy coherent diagram whose
spaces at the objects other than `a₀` and `b₀` have at most one point, and let `g` be the map
of `F` for the morphism `f₀`. Then the homotopy colimit of `F` is homeomorphic to the reduced
mapping cone of `g`, by a homeomorphism that preserves the base points, is the inclusion on the
space at `b₀`, and sends the cylinder over the space at `a₀` to the cylinder of the cone: the
end `0` is glued along `g`, and the end `1` is the tip. -/
theorem exists_homeomorph_mappingCone (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → c ≠ b₀ → Subsingleton (X c)) (g : X a₀ → X b₀)
    (hg : ∀ a, F.map f₀.toPath (fun _ => 0, a) = g a) :
    ∃ e : (Hocolim F).right ≃ₜ Topology.MappingCone g (pt a₀) (pt b₀),
      e (Hocolim F).pt = Topology.MappingCone.base g (pt a₀) (pt b₀) ∧
      (∀ y : X b₀, e (mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) y) =
        Topology.MappingCone.incl g (pt a₀) (pt b₀) y) ∧
      ∀ q : X a₀ × unitInterval,
        e (fromCylinder F f₀ f₁ q) = Topology.MappingCone.cell g (pt a₀) (pt b₀) q := by
  have : Subsingleton (X b₁) := hX b₁ (Ne.symm hab₁) (Ne.symm hb)
  obtain ⟨Φ, hΦpt, hΦk, hΦh⟩ := exists_continuous_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hb hX
    (Topology.MappingCone.base g (pt a₀) (pt b₀))
    ⟨Topology.MappingCone.cell g (pt a₀) (pt b₀), Topology.MappingCone.continuous_cell⟩
    ⟨Topology.MappingCone.incl g (pt a₀) (pt b₀), Topology.MappingCone.continuous_incl⟩
    (fun a => (Topology.MappingCone.cell_zero a).trans
      (congrArg (Topology.MappingCone.incl g (pt a₀) (pt b₀)) (hg a).symm))
    (fun a => Topology.MappingCone.cell_one a) (fun s => Topology.MappingCone.cell_pt s) rfl
  have hnil : mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) (pt b₀) =
      (Hocolim F).pt := mk_base F _ _
  let ψ : Topology.MappingCone g (pt a₀) (pt b₀) → (Hocolim F).right :=
    Topology.MappingCone.lift (fromCylinder F f₀ f₁)
      (fun y => mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) y)
      (fun a => (fromCylinder_zero F f₀ f₁ a).trans (congrArg _ (hg a)))
      (fun a => (fromCylinder_one F f₀ f₁ a).trans hnil.symm)
      (fun s => (fromCylinder_base F f₀ f₁ s).trans hnil.symm)
  have hψ : Continuous ψ :=
    Topology.MappingCone.continuous_lift (continuous_fromCylinder F f₀ f₁)
      (continuous_mk_nil F b₀) _ _ _
  have hΦψ : ∀ c, Φ (ψ c) = c := fun c =>
    Topology.MappingCone.ind (P := fun c => Φ (ψ c) = c) (fun q => hΦh q) (fun y => hΦk y) c
  have hψΦ : ∀ z, ψ (Φ z) = z := by
    intro z
    rcases eq_pt_or_exists_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hX z with rfl | ⟨y, rfl⟩ |
      ⟨q, rfl⟩
    · rw [hΦpt]
      exact hnil
    · rw [hΦk]
      rfl
    · rw [hΦh]
      rfl
  exact ⟨⟨⟨Φ, ψ, hψΦ, hΦψ⟩, Φ.continuous, hψ⟩, hΦpt, hΦk, hΦh⟩

include ha₀ hb₀ hb₁ in
/-- **Contraction of the homotopy colimit over a span with a one-point end.** Let `f` be the
map of the morphism `f₀`, from the space at the apex `a₀` to the space at the end `b₀`. Let
`g` be a pointed map in the other direction, and let `G` and `L` be pointed homotopies from the
identities of the two spaces to `f ∘ g` and to `g ∘ f` that commute with `f` at every time:
`f ∘ L_u = G_u ∘ f`. Then the homotopy colimit is contracted to its base point by a homotopy
that fixes the base point: first `G` and `L` deform the mapping cone of `f` into the cone on
the space at `a₀`, then the cone is pushed to the cone point. -/
theorem exists_contraction_of_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → c ≠ b₀ → Subsingleton (X c)) (g : C(X b₀, X a₀))
    (hg : g (pt b₀) = pt a₀) (G : C(unitInterval × X b₀, X b₀))
    (L : C(unitInterval × X a₀, X a₀)) (hG0 : ∀ y, G (0, y) = y) (hL0 : ∀ a, L (0, a) = a)
    (hG1 : ∀ y, G (1, y) = F.map f₀.toPath (fun _ => 0, g y))
    (hL1 : ∀ a, L (1, a) = g (F.map f₀.toPath (fun _ => 0, a)))
    (hGpt : ∀ u, G (u, pt b₀) = pt b₀) (hLpt : ∀ u, L (u, pt a₀) = pt a₀)
    (hcomm : ∀ u a,
      F.map f₀.toPath (fun _ => 0, L (u, a)) = G (u, F.map f₀.toPath (fun _ => 0, a))) :
    ∃ K : C(unitInterval × (Hocolim F).right, (Hocolim F).right),
      (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (Hocolim F).pt) ∧
        ∀ u, K (u, (Hocolim F).pt) = (Hocolim F).pt := by
  have : Subsingleton (X b₁) := hX b₁ (Ne.symm hab₁) (Ne.symm hb)
  have hfpt : F.map f₀.toPath (fun _ => 0, pt a₀) = pt b₀ := F.map_base _ _
  -- the first homotopy: `G` on the space at `b₀` and `L` on the cylinder
  let h₁ : C(X a₀ × unitInterval, C(unitInterval, (Hocolim F).right)) :=
    ContinuousMap.curry ⟨fun q : (X a₀ × unitInterval) × unitInterval =>
      fromCylinder F f₀ f₁ (L (q.2, q.1.1), q.1.2),
      (continuous_fromCylinder F f₀ f₁).comp
        ((L.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_fst))⟩
  let k₁ : C(X b₀, C(unitInterval, (Hocolim F).right)) :=
    ContinuousMap.curry ⟨fun q : X b₀ × unitInterval =>
      mk F (Quiver.Path.nil : Quiver.Path b₀ b₀) (fun j => j.elim0) (G (q.2, q.1)),
      (continuous_mk_nil F b₀).comp (G.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  obtain ⟨Φ₁, hΦ₁pt, hΦ₁k, hΦ₁h⟩ := exists_continuous_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hb hX
    (ContinuousMap.const unitInterval (Hocolim F).pt) h₁ k₁
    (fun a => ContinuousMap.ext fun u => by
      change fromCylinder F f₀ f₁ (L (u, a), 0) =
        mk F _ _ (G (u, F.map f₀.toPath (fun _ => 0, a)))
      rw [fromCylinder_zero, hcomm])
    (fun a => ContinuousMap.ext fun u => fromCylinder_one F f₀ f₁ _)
    (fun s => ContinuousMap.ext fun u => by
      change fromCylinder F f₀ f₁ (L (u, pt a₀), s) = _
      rw [hLpt]
      exact fromCylinder_base F f₀ f₁ s)
    (ContinuousMap.ext fun u => by
      change mk F _ _ (G (u, pt b₀)) = _
      rw [hGpt]
      exact mk_base F _ _)
  -- the second homotopy: the cone is pushed to the cone point
  let h₂ : C(X a₀ × unitInterval, C(unitInterval, (Hocolim F).right)) :=
    ContinuousMap.curry ⟨fun q : (X a₀ × unitInterval) × unitInterval =>
      fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, q.1.1)), σ (σ q.1.2 * σ q.2)),
      (continuous_fromCylinder F f₀ f₁).comp
        ((g.continuous.comp ((F.map f₀.toPath).continuous.comp
            (continuous_const.prodMk (continuous_fst.comp continuous_fst)))).prodMk
          (unitInterval.continuous_symm.comp
            ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).mul
              (unitInterval.continuous_symm.comp continuous_snd))))⟩
  let k₂ : C(X b₀, C(unitInterval, (Hocolim F).right)) :=
    ContinuousMap.curry ⟨fun q : X b₀ × unitInterval => fromCylinder F f₀ f₁ (g q.1, q.2),
      (continuous_fromCylinder F f₀ f₁).comp
        ((g.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨Φ₂, hΦ₂pt, hΦ₂k, hΦ₂h⟩ := exists_continuous_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hb hX
    (ContinuousMap.const unitInterval (Hocolim F).pt) h₂ k₂
    (fun a => ContinuousMap.ext fun v => by
      change fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, a)), σ (σ 0 * σ v)) =
        fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, a)), v)
      rw [unitInterval.symm_zero, one_mul, unitInterval.symm_symm])
    (fun a => ContinuousMap.ext fun v => by
      change fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, a)), σ (σ 1 * σ v)) = _
      rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]
      exact fromCylinder_one F f₀ f₁ _)
    (fun s => ContinuousMap.ext fun v => by
      change fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, pt a₀)), _) = _
      rw [hfpt, hg]
      exact fromCylinder_base F f₀ f₁ _)
    (ContinuousMap.ext fun v => by
      change fromCylinder F f₀ f₁ (g (pt b₀), v) = _
      rw [hg]
      exact fromCylinder_base F f₀ f₁ v)
  have hc₁ : Continuous fun q : unitInterval × (Hocolim F).right => Φ₁ q.2 q.1 :=
    (ContinuousMap.continuous_uncurry_of_continuous Φ₁).comp continuous_swap
  have hc₂ : Continuous fun q : unitInterval × (Hocolim F).right => Φ₂ q.2 q.1 :=
    (ContinuousMap.continuous_uncurry_of_continuous Φ₂).comp continuous_swap
  let e₁ : C((Hocolim F).right, (Hocolim F).right) :=
    ⟨fun z => Φ₁ z 1, hc₁.comp (continuous_const.prodMk continuous_id)⟩
  have hzero₁ : ∀ z, Φ₁ z 0 = z := by
    intro z
    rcases eq_pt_or_exists_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hX z with rfl | ⟨y, rfl⟩ |
      ⟨⟨a, s⟩, rfl⟩
    · rw [hΦ₁pt]
      rfl
    · rw [hΦ₁k]
      change mk F _ _ (G (0, y)) = _
      rw [hG0]
    · rw [hΦ₁h]
      change fromCylinder F f₀ f₁ (L (0, a), s) = _
      rw [hL0]
  have hzero₂ : ∀ z, Φ₂ z 0 = Φ₁ z 1 := by
    intro z
    rcases eq_pt_or_exists_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hX z with rfl | ⟨y, rfl⟩ |
      ⟨⟨a, s⟩, rfl⟩
    · rw [hΦ₁pt, hΦ₂pt]
      rfl
    · rw [hΦ₁k, hΦ₂k]
      change fromCylinder F f₀ f₁ (g y, 0) = mk F _ _ (G (1, y))
      rw [fromCylinder_zero, hG1]
    · rw [hΦ₁h, hΦ₂h]
      change fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, a)), σ (σ s * σ 0)) =
        fromCylinder F f₀ f₁ (L (1, a), s)
      rw [unitInterval.symm_zero, mul_one, unitInterval.symm_symm, hL1]
  have hone₂ : ∀ z, Φ₂ z 1 = (Hocolim F).pt := by
    intro z
    rcases eq_pt_or_exists_of_span F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hX z with rfl | ⟨y, rfl⟩ |
      ⟨⟨a, s⟩, rfl⟩
    · rw [hΦ₂pt]
      rfl
    · rw [hΦ₂k]
      exact fromCylinder_one F f₀ f₁ _
    · rw [hΦ₂h]
      change fromCylinder F f₀ f₁ (g (F.map f₀.toPath (fun _ => 0, a)), σ (σ s * σ 1)) = _
      rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero]
      exact fromCylinder_one F f₀ f₁ _
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id (Hocolim F).right) e₁ :=
    { toFun := fun q => Φ₁ q.2 q.1
      continuous_toFun := hc₁
      map_zero_left := hzero₁
      map_one_left := fun _ => rfl }
  let H₂ : ContinuousMap.Homotopy e₁ (ContinuousMap.const (Hocolim F).right (Hocolim F).pt) :=
    { toFun := fun q => Φ₂ q.2 q.1
      continuous_toFun := hc₂
      map_zero_left := hzero₂
      map_one_left := hone₂ }
  refine ⟨(H₁.trans H₂).toContinuousMap, fun z => (H₁.trans H₂).apply_zero z,
    fun z => (H₁.trans H₂).apply_one z, fun u => ?_⟩
  change (H₁.trans H₂) (u, (Hocolim F).pt) = _
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change Φ₁ (Hocolim F).pt _ = _
    rw [hΦ₁pt]
    rfl
  · change Φ₂ (Hocolim F).pt _ = _
    rw [hΦ₂pt]
    rfl

end Main

end Hocolim

end HomotopyCoherentDiagram
