/-
The homotopy colimit of a diagram of the shape of a span whose two ends are points.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimPoint
import Canon.Lemmas.HomotopyCoherent.HocolimWeight
import Canon.Lemmas.Topology.SuspensionHomotopy
import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopy colimits over a span with one-point ends

Let `a₀`, `b₀` and `b₁` be three different objects of a category such that the morphisms with
source `a₀` are the identity, one morphism `f₀ : a₀ ⟶ b₀` and one morphism `f₁ : a₀ ⟶ b₁`, and
the morphisms with source `b₀` or `b₁` are identities. Let a homotopy coherent diagram of
pointed spaces have spaces with at most one point at all the objects other than `a₀`. Then
its homotopy colimit is the reduced suspension of the space at `a₀`: the cylinder over `f₀`
is the half `[0, 1/2]` of the suspension and the cylinder over `f₁` is the half `[1/2, 1]`.

## Main results

* `HomotopyCoherentDiagram.Hocolim.exists_homeomorph_suspension`: the homeomorphism.
-/

universe v u w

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

/-- A sequence of composable morphisms that starts at the apex of the span ends at the apex
or at one of the two ends. -/
theorem eq_or_eq_of_path_span {y : C} (p : Quiver.Path a₀ y) : a₀ = y ∨ b₀ = y ∨ b₁ = y := by
  induction p with
  | nil => exact Or.inl rfl
  | cons p f ih =>
    rcases ih with rfl | rfl | rfl
    · rcases ha₀ f with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    · exact Or.inr (Or.inl (hb₀ f).1)
    · exact Or.inr (Or.inr (hb₁ f).1)

/-- The map of a sequence of composable morphisms from the apex of the span to itself is the
identity. -/
theorem map_eq_cast_of_path_span (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) {y : C}
    (p : Quiver.Path a₀ y) (h : a₀ = y) (t : Fin (p.length - 1) → unitInterval) (a : X a₀) :
    F.map p (t, a) = cast (congrArg X h) a := by
  induction p with
  | nil => exact F.map_nil a₀ t a
  | @cons y' z p f ih =>
    subst h
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ p with rfl | rfl | rfl
    · rcases ha₀ f with ⟨h', rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · rw [eqToHom_refl]
        exact (F.map_id_last p t' a).trans (ih rfl _)
      · exact absurd h'.symm hab₀
      · exact absurd h'.symm hab₁
    · exact absurd (hb₀ f).1.symm hab₀
    · exact absurd (hb₁ f).1.symm hab₁

end Shape

section Coord

variable [DecidableEq C] (a₀ b₀ b₁)

/-- The coordinate in the suspension of a point `(fₙ, …, f₁; t₁, …, tₙ; a)` over the span:
half of the weight for the end `b₀`, plus one, minus the weight for the end `b₁`. It is `1/2`
on the space at the apex, it decreases to `0` along the cylinder of the morphism to `b₀`, and
it increases to `1` along the cylinder of the morphism to `b₁`. -/
noncomputable def spanCoord {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) :
    unitInterval :=
  ⟨((weight (· = b₀) p t : ℝ) + 1 - weight (· = b₁) p t) / 2, by
    have h₀ := (weight (· = b₀) p t).2
    have h₁ := (weight (· = b₁) p t).2
    exact ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩⟩

variable {b₀ b₁}

/-- The coordinate in the suspension depends only on the weights for the two ends `b₀` and `b₁`. -/
theorem spanCoord_congr {x y x' y' : C} {p : Quiver.Path x y} {p' : Quiver.Path x' y'}
    {t t' : ℕ → unitInterval} (h₀ : weight (· = b₀) p t = weight (· = b₀) p' t')
    (h₁ : weight (· = b₁) p t = weight (· = b₁) p' t') :
    spanCoord b₀ b₁ p t = spanCoord b₀ b₁ p' t' := by
  simp only [spanCoord, h₀, h₁]

/-- The coordinate in the suspension is `0` where the weight for `b₀` is `0` and the weight for `b₁`
is `1`. -/
theorem spanCoord_eq_zero {x y : C} {p : Quiver.Path x y} {t : ℕ → unitInterval}
    (h₀ : weight (· = b₀) p t = 0) (h₁ : weight (· = b₁) p t = 1) : spanCoord b₀ b₁ p t = 0 :=
  Subtype.ext (by simp [spanCoord, h₀, h₁])

/-- The coordinate in the suspension is `1` where the weight for `b₀` is `1` and the weight for `b₁`
is `0`. -/
theorem spanCoord_eq_one {x y : C} {p : Quiver.Path x y} {t : ℕ → unitInterval}
    (h₀ : weight (· = b₀) p t = 1) (h₁ : weight (· = b₁) p t = 0) : spanCoord b₀ b₁ p t = 1 :=
  Subtype.ext (by simp [spanCoord, h₀, h₁])

variable (b₀ b₁)

/-- The coordinate in the suspension depends continuously on the parameters of the sequence. -/
theorem continuous_spanCoord {x y : C} (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => spanCoord b₀ b₁ p t := by
  have h₀ := continuous_subtype_val.comp (continuous_weight (· = b₀) p)
  have h₁ := continuous_subtype_val.comp (continuous_weight (· = b₁) p)
  exact Continuous.subtype_mk (((h₀.add continuous_const).sub h₁).div_const 2) _

variable (pt)

/-- The function on the pieces of the homotopy colimit to the reduced suspension of the space
at the apex `a₀`: a point of a piece of a sequence that starts at `a₀` goes to the point of
the suspension over it with the coordinate above, and the other pieces go to the base
point. -/
noncomputable def toSuspensionCell ⦃x y : C⦄ (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).right :=
  if h : x = a₀ then Quot.mk _ (cast (congrArg X h) a, spanCoord b₀ b₁ p (extendSeq t))
  else (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt

/-- A point of the piece of a sequence that starts at the apex `a₀` goes to the point of the
suspension over it with the coordinate of the sequence. -/
theorem toSuspensionCell_self {y : C} (p : Quiver.Path a₀ y) (t : ℕ → unitInterval)
    (a : X a₀) :
    toSuspensionCell pt a₀ b₀ b₁ p (fun j => t j) a = Quot.mk _ (a, spanCoord b₀ b₁ p t) :=
  (dif_pos rfl).trans (congrArg (fun s => Quot.mk _ (a, s))
    (spanCoord_congr (weight_congr _ p fun _ hj => extendSeq_restrict t hj)
      (weight_congr _ p fun _ hj => extendSeq_restrict t hj)))

/-- The pieces of the sequences that do not start at the apex `a₀` go to the base point of the
suspension. -/
theorem toSuspensionCell_of_ne {x y : C} (hx : x ≠ a₀) (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    toSuspensionCell pt a₀ b₀ b₁ p t a =
      (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt :=
  dif_neg hx

/-- The base point of every piece goes to the base point of the suspension. -/
theorem toSuspensionCell_base {x y : C} (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) :
    toSuspensionCell pt a₀ b₀ b₁ p t (pt x) =
      (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt := by
  by_cases hx : x = a₀
  · subst hx
    exact (dif_pos rfl).trans
      ((PointedTopCat.suspension_mk_eq_pt_iff (PointedTopCat.of (X x) (pt x)) _).2 (Or.inl rfl))
  · exact toSuspensionCell_of_ne pt a₀ b₀ b₁ hx p t _

variable {a₀ b₀ b₁} {pt}
  {f₀ : a₀ ⟶ b₀} {f₁ : a₀ ⟶ b₁}
  (ha₀ : ∀ {y : C} (f : a₀ ⟶ y), (∃ h : a₀ = y, f = eqToHom h) ∨
    (∃ h : b₀ = y, f = f₀ ≫ eqToHom h) ∨ ∃ h : b₁ = y, f = f₁ ≫ eqToHom h)
  (hb₀ : ∀ {y : C} (f : b₀ ⟶ y), ∃ h : b₀ = y, f = eqToHom h)
  (hb₁ : ∀ {y : C} (f : b₁ ⟶ y), ∃ h : b₁ = y, f = eqToHom h)

include ha₀ hb₀ hb₁ in
/-- The function to the reduced suspension respects the identifications of the homotopy
colimit. -/
theorem toSuspensionCell_rel (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → Subsingleton (X c)) (c c' : HocolimCells X) (h : HocolimRel F c c') :
    cellsLift (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt
        (toSuspensionCell pt a₀ b₀ b₁) c =
      cellsLift (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt
        (toSuspensionCell pt a₀ b₀ b₁) c' := by
  have hS₀ : ∀ {x y : C}, (x ⟶ y) → x = b₀ → y = b₀ := fun f hx => by
    subst hx
    exact (hb₀ f).1.symm
  have hS₁ : ∀ {x y : C}, (x ⟶ y) → x = b₁ → y = b₁ := fun f hx => by
    subst hx
    exact (hb₁ f).1.symm
  refine cellsLift_eq_of_hocolimRel F _ _ ?_ ?_ ?_ ?_ ?_ ?_ c c' h
  · intro x y q t a
    by_cases hx : x = a₀
    · subst hx
      rw [toSuspensionCell_self, toSuspensionCell_self pt x b₀ b₁ q (fun j => skip 0 t j),
        spanCoord_congr (weight_id_first (· = b₀) hab₀ q t) (weight_id_first (· = b₁) hab₁ q t)]
    · rw [toSuspensionCell_of_ne pt a₀ b₀ b₁ hx, toSuspensionCell_of_ne pt a₀ b₀ b₁ hx]
  · intro w x y z p f q t a
    by_cases hw : w = a₀
    · subst hw
      rw [toSuspensionCell_self, toSuspensionCell_self pt w b₀ b₁ _ (fun j => merge p.length t j),
        spanCoord_congr (weight_id_later (· = b₀) p f q t) (weight_id_later (· = b₁) p f q t)]
    · rw [toSuspensionCell_of_ne pt a₀ b₀ b₁ hw, toSuspensionCell_of_ne pt a₀ b₀ b₁ hw]
  · intro w x y z p f q t a ht
    by_cases hw : w = a₀
    · subst hw
      rw [toSuspensionCell_self]
      rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ (p.cons f) with hy | hy | hy
      · subst hy
        rw [map_eq_cast_of_path_span F ha₀ hb₀ hb₁ hab₀ hab₁ (p.cons f) rfl,
          toSuspensionCell_self pt w b₀ b₁ q (fun j => t (p.length + 1 + j))]
        refine congrArg (fun s => Quot.mk _ (a, s)) (spanCoord_congr ?_ ?_)
        · rw [weight_comp, weight_eq_one_of_not (· = b₀) hS₀ (p.cons f) hab₀ t, one_mul]
          rfl
        · rw [weight_comp, weight_eq_one_of_not (· = b₁) hS₁ (p.cons f) hab₁ t, one_mul]
          rfl
      · subst hy
        rw [toSuspensionCell_of_ne pt w b₀ b₁ (Ne.symm hab₀)]
        refine (PointedTopCat.suspension_mk_eq_pt_iff _ _).2 (Or.inr (Or.inl ?_))
        have hz : b₀ = z := eq_of_path_of_forall_eqToHom hb₀ q
        exact spanCoord_eq_zero (weight_eq_zero (· = b₀) p f q t rfl ht)
          (weight_eq_one_of_not (· = b₁) hS₁ _ (fun h => hb (hz.trans h)) t)
      · subst hy
        rw [toSuspensionCell_of_ne pt w b₀ b₁ (Ne.symm hab₁)]
        refine (PointedTopCat.suspension_mk_eq_pt_iff _ _).2 (Or.inr (Or.inr ?_))
        have hz : b₁ = z := eq_of_path_of_forall_eqToHom hb₁ q
        exact spanCoord_eq_one
          (weight_eq_one_of_not (· = b₀) hS₀ _ (fun h => hb (hz.trans h).symm) t)
          (weight_eq_zero (· = b₁) p f q t rfl ht)
    · have ha : a = pt w := (hX w hw).elim _ _
      subst ha
      rw [toSuspensionCell_of_ne pt a₀ b₀ b₁ hw, F.map_base]
      exact (toSuspensionCell_base pt a₀ b₀ b₁ q _).symm
  · intro w x y z z' p f g q t a ht
    by_cases hw : w = a₀
    · subst hw
      rw [toSuspensionCell_self, toSuspensionCell_self pt w b₀ b₁ _ (fun j => skip p.length t j),
        spanCoord_congr (weight_one (· = b₀) p f g q t ht) (weight_one (· = b₁) p f g q t ht)]
    · rw [toSuspensionCell_of_ne pt a₀ b₀ b₁ hw, toSuspensionCell_of_ne pt a₀ b₀ b₁ hw]
  · intro x y z p f t a ht
    by_cases hx : x = a₀
    · subst hx
      rw [toSuspensionCell_self, toSuspensionCell_self,
        spanCoord_congr (weight_one_last (· = b₀) p f t ht) (weight_one_last (· = b₁) p f t ht)]
    · rw [toSuspensionCell_of_ne pt a₀ b₀ b₁ hx, toSuspensionCell_of_ne pt a₀ b₀ b₁ hx]
  · intro x y p t
    exact toSuspensionCell_base pt a₀ b₀ b₁ p t

variable (a₀ b₀ b₁ pt) in
/-- The function to the reduced suspension is continuous on every piece. -/
theorem continuous_toSuspensionCell ⦃x y : C⦄ (p : Quiver.Path x y) :
    Continuous fun q : (Fin p.length → unitInterval) × X x =>
      toSuspensionCell pt a₀ b₀ b₁ p q.1 q.2 := by
  by_cases hx : x = a₀
  · subst hx
    have hc : Continuous fun q : (Fin p.length → unitInterval) × X x =>
        spanCoord b₀ b₁ p (extendSeq q.1) :=
      (continuous_spanCoord b₀ b₁ p).comp (continuous_extendSeq.comp continuous_fst)
    have h : (fun q : (Fin p.length → unitInterval) × X x =>
        toSuspensionCell pt x b₀ b₁ p q.1 q.2) =
          fun q => Quot.mk _ (q.2, spanCoord b₀ b₁ p (extendSeq q.1)) :=
      funext fun q => dif_pos rfl
    rw [h]
    exact continuous_quot_mk.comp (continuous_snd.prodMk hc)
  · have h : (fun q : (Fin p.length → unitInterval) × X x =>
        toSuspensionCell pt a₀ b₀ b₁ p q.1 q.2) = fun _ =>
          (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt :=
      funext fun q => dif_neg hx
    rw [h]
    exact continuous_const

end Coord

section Back

/-- The parameter on the cylinder of the morphism to `b₀` of the point of the suspension with
coordinate `s`: it is `2s`, cut off at `1`. -/
noncomputable def lowerParam (s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))

/-- The parameter on the cylinder of the morphism to `b₁` of the point of the suspension with
coordinate `s`: it is `2 - 2s`, cut off at `1`. -/
noncomputable def upperParam (s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (2 - 2 * (s : ℝ))

/-- For `s ≤ 1/2` the parameter on the cylinder of the morphism to `b₀` is `2s`. -/
theorem coe_lowerParam_of_le {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) :
    (lowerParam s : ℝ) = 2 * s :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    (⟨by have := s.2.1; linarith, by linarith⟩ : 2 * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1))

/-- For `1/2 ≤ s` the parameter on the cylinder of the morphism to `b₀` is `1`. -/
theorem lowerParam_of_ge {s : unitInterval} (h : 1 / 2 ≤ (s : ℝ)) : lowerParam s = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

/-- For `1/2 ≤ s` the parameter on the cylinder of the morphism to `b₁` is `2 - 2s`. -/
theorem coe_upperParam_of_ge {s : unitInterval} (h : 1 / 2 ≤ (s : ℝ)) :
    (upperParam s : ℝ) = 2 - 2 * s :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
    (⟨by have := s.2.2; linarith, by linarith⟩ : 2 - 2 * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1))

/-- For `s ≤ 1/2` the parameter on the cylinder of the morphism to `b₁` is `1`. -/
theorem upperParam_of_le {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) : upperParam s = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

/-- The parameter on the cylinder of the morphism to `b₀` depends continuously on the coordinate of
the suspension. -/
theorem continuous_lowerParam : Continuous lowerParam :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

/-- The parameter on the cylinder of the morphism to `b₁` depends continuously on the coordinate of
the suspension. -/
theorem continuous_upperParam : Continuous upperParam :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))

variable (f₀ : a₀ ⟶ b₀) (f₁ : a₀ ⟶ b₁)

/-- The function on the cylinder over the space at the apex to the homotopy colimit: the half
`[0, 1/2]` of the cylinder goes to the cylinder of the morphism to `b₀`, and the half
`[1/2, 1]` to the cylinder of the morphism to `b₁`. -/
noncomputable def fromCylinder (q : X a₀ × unitInterval) : (Hocolim F).right :=
  if (q.2 : ℝ) ≤ 1 / 2 then mk F f₀.toPath (fun _ => lowerParam q.2) q.1
  else mk F f₁.toPath (fun _ => upperParam q.2) q.1

/-- For `s ≤ 1/2` the point `(a, s)` of the cylinder goes to the point over `a` of the cylinder of
the morphism to `b₀` with the parameter `lowerParam s`. -/
theorem fromCylinder_of_le (a : X a₀) {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) :
    fromCylinder F f₀ f₁ (a, s) = mk F f₀.toPath (fun _ => lowerParam s) a :=
  if_pos h

/-- Where all its parameters are `1`, the point of the cylinder of a morphism is the point of
the space at its source; so the two cylinders agree there. -/
theorem mk_toPath_one_eq (a : X a₀) :
    mk F f₀.toPath (fun _ => 1) a = mk F f₁.toPath (fun _ => 1) a :=
  (mk_one_last F Quiver.Path.nil f₀ (fun _ => 1) a rfl).trans
    (mk_one_last F Quiver.Path.nil f₁ (fun _ => 1) a rfl).symm

/-- For `1/2 ≤ s` the point `(a, s)` of the cylinder goes to the point over `a` of the cylinder of
the morphism to `b₁` with the parameter `upperParam s`. -/
theorem fromCylinder_of_ge (a : X a₀) {s : unitInterval} (h : 1 / 2 ≤ (s : ℝ)) :
    fromCylinder F f₀ f₁ (a, s) = mk F f₁.toPath (fun _ => upperParam s) a := by
  by_cases h' : (s : ℝ) ≤ 1 / 2
  · rw [fromCylinder_of_le F f₀ f₁ a h', lowerParam_of_ge h, upperParam_of_le h']
    exact mk_toPath_one_eq F f₀ f₁ a
  · exact if_neg h'

/-- The function on the cylinder over the space at the apex to the homotopy colimit is continuous.
-/
theorem continuous_fromCylinder : Continuous (fromCylinder F f₀ f₁) := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · exact (continuous_mk F f₀.toPath).comp
      ((continuous_pi fun _ => continuous_lowerParam.comp continuous_snd).prodMk continuous_fst)
  · exact (continuous_mk F f₁.toPath).comp
      ((continuous_pi fun _ => continuous_upperParam.comp continuous_snd).prodMk continuous_fst)
  · rintro ⟨a, s⟩ hs
    have hs' : (s : ℝ) = 1 / 2 := hs
    rw [lowerParam_of_ge hs'.ge, upperParam_of_le hs'.le]
    exact mk_toPath_one_eq F f₀ f₁ a

/-- The points of the cylinder that are collapsed in the suspension go to the base point of
the homotopy colimit, if the spaces at the two ends have at most one point. -/
theorem fromCylinder_eq_pt [Subsingleton (X b₀)] [Subsingleton (X b₁)] (q : X a₀ × unitInterval)
    (hq : PointedTopCat.SuspensionCollapsed (pt a₀) q) :
    fromCylinder F f₀ f₁ q = (Hocolim F).pt := by
  obtain ⟨a, s⟩ := q
  rcases hq with ha | hs | hs
  · have ha' : a = pt a₀ := ha
    subst ha'
    rw [fromCylinder]
    split_ifs
    · exact mk_base F _ _
    · exact mk_base F _ _
  · have hs' : s = 0 := hs
    subst hs'
    have h0 : lowerParam 0 = 0 :=
      Subtype.ext ((coe_lowerParam_of_le (by norm_num)).trans (by norm_num))
    rw [fromCylinder_of_le F f₀ f₁ a (by norm_num), h0]
    have h := mk_zero F Quiver.Path.nil f₀ Quiver.Path.nil (fun _ => 0) a rfl
    rw [Subsingleton.elim (F.map (Quiver.Path.nil.cons f₀) (fun j => (0 : unitInterval), a))
      (pt b₀)] at h
    exact h.trans (mk_base F _ _)
  · have hs' : s = 1 := hs
    subst hs'
    have h0 : upperParam 1 = 0 :=
      Subtype.ext ((coe_upperParam_of_ge (by norm_num)).trans (by norm_num))
    rw [fromCylinder_of_ge F f₀ f₁ a (by norm_num), h0]
    have h := mk_zero F Quiver.Path.nil f₁ Quiver.Path.nil (fun _ => 0) a rfl
    rw [Subsingleton.elim (F.map (Quiver.Path.nil.cons f₁) (fun j => (0 : unitInterval), a))
      (pt b₁)] at h
    exact h.trans (mk_base F _ _)

end Back

section Main

variable (f₀ : a₀ ⟶ b₀) (f₁ : a₀ ⟶ b₁)
  (ha₀ : ∀ {y : C} (f : a₀ ⟶ y), (∃ h : a₀ = y, f = eqToHom h) ∨
    (∃ h : b₀ = y, f = f₀ ≫ eqToHom h) ∨ ∃ h : b₁ = y, f = f₁ ≫ eqToHom h)
  (hb₀ : ∀ {y : C} (f : b₀ ⟶ y), ∃ h : b₀ = y, f = eqToHom h)
  (hb₁ : ∀ {y : C} (f : b₁ ⟶ y), ∃ h : b₁ = y, f = eqToHom h)

include ha₀ hb₀ hb₁ in
/-- Every point of the piece of a sequence of non-identity morphisms that starts at the apex of
the span comes from the cylinder, over the same point of the space at the apex. -/
theorem exists_fromCylinder_eq_mk (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) {y : C}
    (p : Quiver.Path a₀ y) (hp : Burnside.NoIdentity p) (t : Fin p.length → unitInterval)
    (a : X a₀) : ∃ s : unitInterval, fromCylinder F f₀ f₁ (a, s) = mk F p t a := by
  cases p with
  | nil =>
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
    rw [fromCylinder_of_le F f₀ f₁ a (le_refl _), lowerParam_of_ge (le_refl _)]
    refine (mk_one_last F Quiver.Path.nil f₀ (fun _ => 1) a rfl).trans ?_
    congr 1
    exact funext fun j => j.elim0
  | @cons y' _ p' e =>
    rw [Burnside.noIdentity_cons] at hp
    cases p' with
    | nil =>
      have h01 : ∀ j : Fin (Quiver.Path.nil.cons e).length, j = ⟨0, Nat.one_pos⟩ := fun j =>
        Fin.ext (Nat.lt_one_iff.1 j.2)
      have hs := (t ⟨0, Nat.one_pos⟩).2
      rcases ha₀ e with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩
      · exact absurd he (hp.2 h)
      · subst h
        rw [eqToHom_refl, Category.comp_id] at he
        subst he
        have hle : ((t ⟨0, Nat.one_pos⟩ : ℝ) / 2) ≤ 1 / 2 := by linarith [hs.2]
        refine ⟨⟨(t ⟨0, Nat.one_pos⟩ : ℝ) / 2, by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rw [fromCylinder_of_le F e f₁ a hle]
        congr 1
        funext j
        rw [h01 j]
        exact Subtype.ext ((coe_lowerParam_of_le hle).trans (by ring))
      · subst h
        rw [eqToHom_refl, Category.comp_id] at he
        subst he
        have hge : 1 / 2 ≤ 1 - (t ⟨0, Nat.one_pos⟩ : ℝ) / 2 := by linarith [hs.2]
        refine ⟨⟨1 - (t ⟨0, Nat.one_pos⟩ : ℝ) / 2, by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        rw [fromCylinder_of_ge F f₀ e a hge]
        congr 1
        funext j
        rw [h01 j]
        exact Subtype.ext ((coe_upperParam_of_ge hge).trans (by ring))
    | @cons y'' _ p'' e' =>
      exfalso
      rw [Burnside.noIdentity_cons] at hp
      obtain ⟨⟨-, he'⟩, he⟩ := hp
      rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ (p''.cons e') with h | h | h
      · subst h
        rcases eq_or_eq_of_path_span ha₀ hb₀ hb₁ p'' with h' | h' | h'
        · subst h'
          rcases ha₀ e' with ⟨h'', he''⟩ | ⟨h'', -⟩ | ⟨h'', -⟩
          · exact he' h'' he''
          · exact hab₀ h''.symm
          · exact hab₁ h''.symm
        · subst h'
          exact hab₀ (hb₀ e').1.symm
        · subst h'
          exact hab₁ (hb₁ e').1.symm
      · subst h
        obtain ⟨h', he''⟩ := hb₀ e
        exact he h' he''
      · subst h
        obtain ⟨h', he''⟩ := hb₁ e
        exact he h' he''

include ha₀ hb₀ hb₁ in
/-- Every point of the homotopy colimit over the span comes from the cylinder over the space
at the apex. -/
theorem exists_fromCylinder_eq (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → Subsingleton (X c)) (z : (Hocolim F).right) :
    ∃ q : X a₀ × unitInterval, fromCylinder F f₀ f₁ q = z := by
  have : Subsingleton (X b₀) := hX b₀ (Ne.symm hab₀)
  have : Subsingleton (X b₁) := hX b₁ (Ne.symm hab₁)
  have hpt : fromCylinder F f₀ f₁ (pt a₀, 0) = (Hocolim F).pt :=
    fromCylinder_eq_pt F f₀ f₁ _ (Or.inl rfl)
  rcases exists_noIdentity F z with rfl | ⟨x, y, p, t, a, hp, rfl⟩
  · exact ⟨_, hpt⟩
  · by_cases hx : a₀ = x
    · subst hx
      obtain ⟨s, hs⟩ := exists_fromCylinder_eq_mk F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ p hp t a
      exact ⟨(a, s), hs⟩
    · have ha : a = pt x := (hX x (Ne.symm hx)).elim _ _
      subst ha
      exact ⟨_, hpt.trans (mk_base F p t).symm⟩

include ha₀ hb₀ hb₁ in
/-- **The homotopy colimit over a span with one-point ends is a reduced suspension.** Let
`a₀`, `b₀`, `b₁` be three different objects of a category such that every morphism with
source `a₀` is an identity, the morphism `f₀ : a₀ ⟶ b₀` or the morphism `f₁ : a₀ ⟶ b₁`, and
every morphism with source `b₀` or `b₁` is an identity. Let `F` be a homotopy coherent
diagram whose spaces at the objects other than `a₀` have at most one point. Then the homotopy
colimit of `F` is homeomorphic to the reduced suspension of the space at `a₀`, by a
homeomorphism that preserves the base points and sends the space at `a₀` to the middle of the
suspension. -/
theorem exists_homeomorph_suspension (hab₀ : a₀ ≠ b₀) (hab₁ : a₀ ≠ b₁) (hb : b₀ ≠ b₁)
    (hX : ∀ c, c ≠ a₀ → Subsingleton (X c)) :
    ∃ e : (Hocolim F).right ≃ₜ
        (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).right,
      e (Hocolim F).pt = (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).pt ∧
      ∀ a : X a₀, e (mk F (Quiver.Path.nil : Quiver.Path a₀ a₀) (fun j => j.elim0) a) =
        Quot.mk _ (a, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  classical
  have : Subsingleton (X b₀) := hX b₀ (Ne.symm hab₀)
  have : Subsingleton (X b₁) := hX b₁ (Ne.symm hab₁)
  let φ : (Hocolim F).right →
      (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).right :=
    lift F _ (toSuspensionCell pt a₀ b₀ b₁)
      (toSuspensionCell_rel F ha₀ hb₀ hb₁ hab₀ hab₁ hb hX)
  let ψ : (PointedTopCat.suspension.obj (PointedTopCat.of (X a₀) (pt a₀))).right →
      (Hocolim F).right :=
    Quot.lift (fromCylinder F f₀ f₁) fun p q hpq =>
      (fromCylinder_eq_pt F f₀ f₁ p hpq.1).trans (fromCylinder_eq_pt F f₀ f₁ q hpq.2).symm
  have hφψ : ∀ c, φ (ψ c) = c := by
    intro c
    induction c using Quot.ind with
    | mk q =>
      obtain ⟨a, s⟩ := q
      change φ (fromCylinder F f₀ f₁ (a, s)) = _
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [fromCylinder_of_le F f₀ f₁ a hs]
        refine (toSuspensionCell_self pt a₀ b₀ b₁ f₀.toPath (fun _ => lowerParam s) a).trans ?_
        refine congrArg (fun r => Quot.mk _ (a, r)) (Subtype.ext ?_)
        change ((weight (· = b₀) f₀.toPath (fun _ => lowerParam s) : ℝ) + 1 -
          weight (· = b₁) f₀.toPath (fun _ => lowerParam s)) / 2 = s
        rw [weight_toPath_of_pos (· = b₀) f₀ _ rfl, weight_toPath_of_neg (· = b₁) f₀ _ hb,
          coe_lowerParam_of_le hs]
        norm_num
      · have hs' : 1 / 2 ≤ (s : ℝ) := (not_le.1 hs).le
        rw [fromCylinder_of_ge F f₀ f₁ a hs']
        refine (toSuspensionCell_self pt a₀ b₀ b₁ f₁.toPath (fun _ => upperParam s) a).trans ?_
        refine congrArg (fun r => Quot.mk _ (a, r)) (Subtype.ext ?_)
        change ((weight (· = b₀) f₁.toPath (fun _ => upperParam s) : ℝ) + 1 -
          weight (· = b₁) f₁.toPath (fun _ => upperParam s)) / 2 = s
        rw [weight_toPath_of_neg (· = b₀) f₁ _ (Ne.symm hb),
          weight_toPath_of_pos (· = b₁) f₁ _ rfl, coe_upperParam_of_ge hs']
        norm_num
  have hψφ : ∀ z, ψ (φ z) = z := by
    intro z
    obtain ⟨q, rfl⟩ := exists_fromCylinder_eq F f₀ f₁ ha₀ hb₀ hb₁ hab₀ hab₁ hX z
    exact congrArg ψ (hφψ (Quot.mk _ q))
  refine ⟨⟨⟨φ, ψ, hψφ, hφψ⟩, continuous_lift F _ _ _ (continuous_toSuspensionCell pt a₀ b₀ b₁),
    continuous_quot_lift _ (continuous_fromCylinder F f₀ f₁)⟩, rfl, fun a => ?_⟩
  refine (dif_pos rfl).trans (congrArg (fun r => Quot.mk _ (a, r)) (Subtype.ext ?_))
  change (((1 : unitInterval) : ℝ) + 1 - ((1 : unitInterval) : ℝ)) / 2 = 1 / 2
  norm_num

end Main

end Hocolim

end HomotopyCoherentDiagram
