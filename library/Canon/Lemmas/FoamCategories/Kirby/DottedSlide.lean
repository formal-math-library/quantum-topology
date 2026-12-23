/-
A dot on a composite of cobordisms may sit at any port of its component.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedRigidity

/-!
# Dots on composites

A dot on the upper or on the lower of two composed dotted cobordisms is a dot on their composite,
at any port of the composite on the same component.  So a dot above a cobordism may be moved to
every end of the component it sits on, and a dot above is a dot below.

## Main results

* `FoamCat.comp_addDots`, `FoamCat.addDots_comp`: dots on a composite.
* `FoamCat.comp_dotAt`, `FoamCat.dotAt_comp`: a dot on a cobordism.
-/

open BarNatan Finset
open BarNatan.Cobordism (keepPort lowPort upPort Mid)

noncomputable section

namespace FoamCat

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- Dots added to one port of a class, summed over a set of classes. -/
theorem sum_sup_addDots (C : DottedCobordism O O') (p : Port O O') (n : ℕ)
    (S : Finset (Port O O')) (hS : ∀ x ∈ S, ∀ y, C.rel.r x y → y ∈ S) :
    ∑ r ∈ S.image C.toCobordism.cls, r.sup (C.addDots p n).dots =
      ∑ r ∈ S.image C.toCobordism.cls, r.sup C.dots + if p ∈ S then n else 0 := by
  have hcls : ∀ r ∈ S.image C.toCobordism.cls, r.sup (C.addDots p n).dots =
      r.sup C.dots + if r = C.toCobordism.cls p then n else 0 := fun r hr => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    refine ((C.addDots p n).sup_dots_cls x).trans ?_
    rw [C.sup_dots_cls x]
    refine congrArg (C.dots x + ·) (if_congr ⟨fun h => C.toCobordism.cls_eq_of_rel (C.rel.symm h),
      fun h => ?_⟩ rfl rfl)
    exact C.rel.symm ((Cobordism.mem_cls C.toCobordism).1
      (h ▸ (Cobordism.mem_cls C.toCobordism).2 (C.rel.refl p)))
  rw [sum_congr rfl hcls, sum_add_distrib, sum_ite_eq']
  refine congrArg (_ + ·) (if_congr ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩ rfl rfl)
  obtain ⟨x, hx, e⟩ := mem_image.1 h
  exact hS x hx p ((Cobordism.mem_cls C.toCobordism).1
    (e ▸ (Cobordism.mem_cls C.toCobordism).2 (C.rel.refl p)))

variable (C : DottedCobordism O O') (C' : DottedCobordism O' O'')

/-- The dots of a glued component with dots added above. -/
theorem glueDots_addDots (p : Port O' O'') (n : ℕ) (z : Mid O O' O'') :
    C.glueDots (C'.addDots p n) (C.toCobordism.glueCls C'.toCobordism z) =
      C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) +
        if (C.toCobordism.glue C'.toCobordism).r z (upPort O p) then n else 0 := by
  unfold DottedCobordism.glueDots
  rw [add_assoc]
  refine congrArg (_ + ·) ((sum_sup_addDots C' p n _ fun x hx y hxy => ?_).trans
    (congrArg (_ + ·) (if_congr ?_ rfl rfl)))
  · simp only [mem_filter, mem_univ, true_and, Cobordism.mem_glueCls] at hx ⊢
    exact (C.toCobordism.glue C'.toCobordism).trans hx
      (C.toCobordism.glue_upPort C'.toCobordism hxy)
  · simp only [mem_filter, mem_univ, true_and, Cobordism.mem_glueCls]

/-- The dots of a glued component with dots added below. -/
theorem glueDots_addDots_left (p : Port O O') (n : ℕ) (z : Mid O O' O'') :
    (C.addDots p n).glueDots C' (C.toCobordism.glueCls C'.toCobordism z) =
      C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) +
        if (C.toCobordism.glue C'.toCobordism).r z (lowPort O'' p) then n else 0 := by
  unfold DottedCobordism.glueDots
  rw [add_right_comm]
  refine congrArg (· + _) ((sum_sup_addDots C p n _ fun x hx y hxy => ?_).trans
    (congrArg (_ + ·) (if_congr ?_ rfl rfl)))
  · simp only [mem_filter, mem_univ, true_and, Cobordism.mem_glueCls] at hx ⊢
    exact (C.toCobordism.glue C'.toCobordism).trans hx
      (C.toCobordism.glue_lowPort C'.toCobordism hxy)
  · simp only [mem_filter, mem_univ, true_and, Cobordism.mem_glueCls]

/-- **A dot on the upper of two cobordisms** is a dot on the composite, at any port of the
component it lies on. -/
theorem comp_addDots {p : Port O' O''} {q : Port O O''} (n : ℕ)
    (h : (C.toCobordism.glue C'.toCobordism).r (keepPort O' q) (upPort O p)) :
    C.comp (C'.addDots p n) = (C.comp C').addDots q n := by
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) ?_
  · refine (glueDots_addDots C C' p n _).trans (congrArg (_ + ·) (if_congr ?_ rfl rfl))
    exact ⟨fun hx => (C.toCobordism.glue C'.toCobordism).trans h
        ((C.toCobordism.glue C'.toCobordism).symm hx),
      fun hx => (C.toCobordism.glue C'.toCobordism).trans
        ((C.toCobordism.glue C'.toCobordism).symm hx) h⟩
  · refine congrArg (C.closed + C'.closed + ·) (Multiset.map_congr rfl fun K hK => ?_)
    obtain ⟨hK', hno⟩ := mem_filter.1 hK
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK'
    refine congrArg₂ Prod.mk rfl ((glueDots_addDots C C' p n z).trans ?_)
    rw [if_neg fun hz => hno q ((Cobordism.mem_glueCls _ _).2
      ((C.toCobordism.glue C'.toCobordism).trans hz
        ((C.toCobordism.glue C'.toCobordism).symm h)))]
    rfl

/-- **A dot on the lower of two cobordisms** is a dot on the composite, at any port of the
component it lies on. -/
theorem addDots_comp {p : Port O O'} {q : Port O O''} (n : ℕ)
    (h : (C.toCobordism.glue C'.toCobordism).r (keepPort O' q) (lowPort O'' p)) :
    (C.addDots p n).comp C' = (C.comp C').addDots q n := by
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) ?_
  · refine (glueDots_addDots_left C C' p n _).trans (congrArg (_ + ·) (if_congr ?_ rfl rfl))
    exact ⟨fun hx => (C.toCobordism.glue C'.toCobordism).trans h
        ((C.toCobordism.glue C'.toCobordism).symm hx),
      fun hx => (C.toCobordism.glue C'.toCobordism).trans
        ((C.toCobordism.glue C'.toCobordism).symm hx) h⟩
  · refine congrArg (C.closed + C'.closed + ·) (Multiset.map_congr rfl fun K hK => ?_)
    obtain ⟨hK', hno⟩ := mem_filter.1 hK
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK'
    refine congrArg₂ Prod.mk rfl ((glueDots_addDots_left C C' p n z).trans ?_)
    rw [if_neg fun hz => hno q ((Cobordism.mem_glueCls _ _).2
      ((C.toCobordism.glue C'.toCobordism).trans hz
        ((C.toCobordism.glue C'.toCobordism).symm h)))]
    rfl

/-- The port of a cobordism over a port of the product cobordism above it. -/
def topPort (O : Smoothing k) : Port O' O' → Port O O'
  | .inl i => .inl i
  | .inr (.inl l) => .inr (.inr l)
  | .inr (.inr l) => .inr (.inr l)

/-- The port of a cobordism under a port of the product cobordism below it. -/
def bottomPort (O' : Smoothing k) : Port O O → Port O O'
  | .inl i => .inl i
  | .inr (.inl l) => .inr (.inl l)
  | .inr (.inr l) => .inr (.inl l)

/-- **A dot above a cobordism** is a dot on it. -/
theorem comp_dotAt (p : Port O' O') : C.comp (dotAt O' p) = C.addDots (topPort O p) 1 := by
  refine (comp_addDots C (DottedCobordism.id O') 1 (q := topPort O p) ?_).trans
    (congrArg (fun D =>
       DottedCobordism.addDots D (topPort O p) 1) C.comp_id)
  refine (Cobordism.glue_id_right_iff C.toCobordism _ _).2 ?_
  rcases p with i | l | l <;> exact C.rel.refl _

/-- **A dot below a cobordism** is a dot on it. -/
theorem dotAt_comp (p : Port O O) : (dotAt O p).comp C = C.addDots (bottomPort O' p) 1 := by
  refine (addDots_comp (DottedCobordism.id O) C 1 (q := bottomPort O' p) ?_).trans
    (congrArg (fun D =>
      DottedCobordism.addDots D (bottomPort O' p) 1) C.id_comp)
  refine (Cobordism.glue_id_left_iff C.toCobordism _ _).2 ?_
  rcases p with i | l | l <;> exact C.rel.refl _

/-- Dots on two ports of one component agree. -/
theorem addDots_congr {x y : Port O O'} (h : C.rel.r x y) (n : ℕ) :
    C.addDots x n = C.addDots y n :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl)
    (fun _ => congrArg (C.dots _ + ·) (if_congr
      ⟨fun e => C.rel.trans (C.rel.symm h) e, fun e => C.rel.trans h e⟩ rfl rfl)) rfl

end FoamCat

end
