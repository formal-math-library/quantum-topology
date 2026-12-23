/-
A circle split between two surfaces.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DeloopBeside
import Canon.Lemmas.ClarkMorrisonWalker.LabelledSurface
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CylinderIso

/-!
# A circle split between two surfaces

One of some circles without marks is capped off by a disc without a dot or with one, so the object
of the circles is two copies of that of the others.  Let one surface onto the circles split this one
from another, and let one surface from them merge it with another.  With the disc added both
consist of cylinders, and so the circles split into the source of the first surface and the target
of the second.

## Main definitions and results

* `ClarkMorrisonWalker.CircleSplit.cap`, `cup`: the discs at a circle.
* `ClarkMorrisonWalker.CircleSplit.comp_cap_eq_zero`: two discs without dots make a sphere.
* `ClarkMorrisonWalker.CircleSplit.exists_split`: the circles split between two surfaces.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface PairCancel DisCob DeloopBeside

/-- A glued surface connects its ends if each middle circle is, in one of the two surfaces, in the
component of one that leads to the lower end, and in that of one that leads to the upper end. -/
theorem DisorientedSurface.connects_comp_of {S T U : DisorientedSmoothing}
    {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    (hf : Function.Surjective f.upperComp) (hg : Function.Surjective g.lowerComp)
    (low : ∀ c, ∃ c', (f.upperComp c = f.upperComp c' ∨ g.lowerComp c = g.lowerComp c') ∧
      f.upperComp c' ∈ Set.range f.lowerComp)
    (up : ∀ c, ∃ c', (f.upperComp c = f.upperComp c' ∨ g.lowerComp c = g.lowerComp c') ∧
      g.lowerComp c' ∈ Set.range g.upperComp) : (f.comp g).Connects := by
  let e := (f.componentComp g).symm
  have low' : ∀ c, (f.comp g).lowerComp c = e (Quot.mk _ (inl (f.lowerComp c))) :=
    Quot.ind fun p => by rcases p with p | p <;> rfl
  have up' : ∀ c, (f.comp g).upperComp c = e (Quot.mk _ (inr (g.upperComp c))) :=
    Quot.ind fun p => by rcases p with p | p <;> rfl
  have glue : ∀ c, (Quot.mk (f.ComponentJoined g) (inl (f.upperComp c))) =
      Quot.mk _ (inr (g.lowerComp c)) := fun c => Quot.sound ⟨c, rfl, rfl⟩
  have eq : ∀ {c c'}, (f.upperComp c = f.upperComp c' ∨ g.lowerComp c = g.lowerComp c') →
      Quot.mk (f.ComponentJoined g) (inl (f.upperComp c)) = Quot.mk _ (inl (f.upperComp c')) := by
    rintro c c' (h | h)
    · rw [h]
    · rw [glue, h, glue]
  have all : ∀ k, ∃ c, e (Quot.mk _ (inl (f.upperComp c))) = k := fun k => by
    obtain ⟨⟨k | k⟩, rfl⟩ := e.surjective k
    · obtain ⟨c, rfl⟩ := hf k
      exact ⟨c, rfl⟩
    · obtain ⟨c, rfl⟩ := hg k
      exact ⟨c, congrArg e (glue c)⟩
  constructor <;> intro k <;> obtain ⟨c, rfl⟩ := all k
  · obtain ⟨c', h, b, hb⟩ := low c
    exact ⟨b, (low' b).trans (by rw [hb, eq h])⟩
  · obtain ⟨c', h, b, hb⟩ := up c
    exact ⟨b, (up' b).trans (by rw [hb, eq h, glue])⟩

namespace CircleSplit

variable {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] (c₀ : S.Circle)

/-- The other circles. -/
abbrev Rest : DisorientedSmoothing := .ofCircles {c : S.Circle // c ≠ c₀}

open scoped Classical in
/-- The circles are the others and one more. -/
def restIso : SmoothingIso (withCircle (Rest c₀)) S where
  circle :=
    { toFun := Sum.elim Subtype.val fun _ => c₀
      invFun := fun c => if h : c = c₀ then inr () else inl ⟨c, h⟩
      left_inv := by
        rintro (c | u)
        exacts [dif_neg c.2, dif_pos rfl]
      right_inv := fun c => by
        by_cases h : c = c₀
        · exact (congrArg (Sum.elim Subtype.val fun _ => c₀) (dif_pos h)).trans h.symm
        · exact congrArg (Sum.elim Subtype.val fun _ => c₀) (dif_neg h) }
  source := ⟨Sum.elim PEmpty.elim PEmpty.elim, isEmptyElim, by rintro (s | s) <;> exact s.elim,
    fun s => isEmptyElim s⟩
  sink := ⟨Sum.elim PEmpty.elim PEmpty.elim, isEmptyElim, by rintro (s | s) <;> exact s.elim,
    fun s => isEmptyElim s⟩
  interval_source s := (s.elim PEmpty.elim PEmpty.elim)

/-- The circle itself is the new one. -/
theorem restIso_symm_self : (restIso c₀).circle.symm c₀ = inr () := dif_pos rfl

variable {c₀} in
/-- Any other circle is one of the others. -/
theorem restIso_symm_of_ne {c : S.Circle} (h : c ≠ c₀) :
    (restIso c₀).circle.symm c = inl ⟨c, h⟩ := dif_neg h

/-- The disc with `e` dots under the circle, a product elsewhere. -/
def cap (e : ℕ) : DisorientedSurface S (Rest c₀) :=
  (capBeside (Rest c₀) e).carry (restIso c₀) (.refl _)

/-- The disc with `d` dots over the circle, a product elsewhere. -/
def cup (d : ℕ) : DisorientedSurface (Rest c₀) S :=
  (cupBeside (Rest c₀) d).carry (.refl _) (restIso c₀)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The identity of the circles with one of them capped off. -/
theorem id_eq : 𝟙 (of S : DisCob R ω) =
    ofSurface (cap c₀ 0) ≫ ofSurface (cup c₀ 1) + ofSurface (cap c₀ 1) ≫ ofSurface (cup c₀ 0) := by
  have h : ∀ d e, (ofSurface (cap c₀ e) ≫ ofSurface (cup c₀ d) : (of S : DisCob R ω) ⟶ of S) =
      (smoothingIso (restIso c₀)).inv ≫ (ofSurface (capBeside _ e) ≫ ofSurface (cupBeside _ d)) ≫
        (smoothingIso (restIso c₀)).hom := fun d e => by
    rw [cap, cup, ofSurface_carry, ofSurface_carry]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, h, ← Preadditive.comp_add, ← Preadditive.add_comp, ← id_withCircle, Category.id_comp,
    Iso.inv_hom_id]

/-- A disc over the circle and one under it, without dots, vanish. -/
theorem cup_cap :
    (ofSurface (cup c₀ 0) : (of _ : DisCob R ω) ⟶ of S) ≫ ofSurface (cap c₀ 0) = 0 := by
  rw [cap, cup, ofSurface_carry, ofSurface_carry]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (ofSurface _) (ofSurface _), cupBeside_comp_capBeside, if_neg (by decide),
    Limits.zero_comp, Limits.comp_zero]

/-- Every component of the first surface meets the circles. -/
theorem surjective_cap (e : ℕ) : Function.Surjective (cap c₀ e).lowerComp := by
  let F := fun x => (cap c₀ e).compOf ((capBeside _ e).regionOf (inl x))
  rintro ⟨(c | x) | u⟩
  exacts [⟨Quot.mk _ (inl c.1), congrArg F (restIso_symm_of_ne c.2)⟩, x.1.elim,
    ⟨Quot.mk _ (inl c₀), congrArg F (restIso_symm_self c₀)⟩]

/-- Every component of the second surface meets the circles. -/
theorem surjective_cup (d : ℕ) : Function.Surjective (cup c₀ d).upperComp := by
  let F := fun x => (cup c₀ d).compOf ((cupBeside _ d).regionOf (inr (inl x)))
  rintro ⟨_ | (c | x)⟩
  exacts [⟨Quot.mk _ (inl c₀), congrArg F (restIso_symm_self c₀)⟩,
    ⟨Quot.mk _ (inl c.1), congrArg F (restIso_symm_of_ne c.2)⟩, x.1.elim]

variable {c₀}

/-- Under another circle the first surface is a cylinder. -/
theorem cap_lowerComp (e : ℕ) {c : S.Circle} (h : c ≠ c₀) :
    (cap c₀ e).lowerComp (Quot.mk _ (inl c)) ∈ Set.range (cap c₀ e).upperComp :=
  ⟨Quot.mk _ (inl ⟨c, h⟩), (congrArg (fun x => (cap c₀ e).compOf ((capBeside _ e).regionOf (inl x)))
    (restIso_symm_of_ne h)).symm⟩

/-- Over another circle the second surface is a cylinder. -/
theorem cup_upperComp (d : ℕ) {c : S.Circle} (h : c ≠ c₀) :
    (cup c₀ d).upperComp (Quot.mk _ (inl c)) ∈ Set.range (cup c₀ d).lowerComp :=
  ⟨Quot.mk _ (inl ⟨c, h⟩), (congrArg
    (fun x => (cup c₀ d).compOf ((cupBeside _ d).regionOf (inr (inl x))))
      (restIso_symm_of_ne h)).symm⟩

/-- The disc under the circle has Euler characteristic one. -/
theorem eulerChar_cap : (cap c₀ 0).eulerChar = 1 := by
  have : IsEmpty (Rest c₀).Source := inferInstanceAs (IsEmpty PEmpty)
  rw [eulerChar_eq_finsum]
  refine (finsum_eq_single _ (inr ()) ?_).trans rfl
  rintro ((c | x) | u) h
  exacts [rfl, x.1.elim, absurd rfl h]

/-- The disc over the circle has Euler characteristic one. -/
theorem eulerChar_cup : (cup c₀ 0).eulerChar = 1 := by
  have : IsEmpty (Rest c₀).Sink := inferInstanceAs (IsEmpty PEmpty)
  rw [eulerChar_eq_finsum]
  refine (finsum_eq_single _ none ?_).trans ?_
  · rintro (_ | (c | x)) hr
    · exact absurd rfl hr
    · exact (congrArg (fun n : ℕ => (0 : ℤ) - n)
        (Nat.card_eq_zero.2 (.inl ⟨fun k => Option.some_ne_none _ k.2.symm⟩))).trans (sub_zero 0)
    · exact x.1.elim
  · exact congrArg (fun n : ℕ => (2 : ℤ) - n)
      ((Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans Nat.card_unique)

variable {A B : DisorientedSmoothing}

/-- **Two discs on the two sides of one circle make a sphere**, so without dots the composite
vanishes. -/
theorem comp_eq_zero_of_discs {x : DisorientedSurface A S} {y : DisorientedSurface S B}
    (hx : ∀ p, x.regionOf p = x.regionOf (inr (inl c₀)) → p = inr (inl c₀))
    (hy : ∀ p, y.regionOf p = y.regionOf (inl c₀) → p = inl c₀)
    (hex : x.euler (x.regionOf (inr (inl c₀))) = 1) (hey : y.euler (y.regionOf (inl c₀)) = 1)
    (hd : x.dots (x.regionOf (inr (inl c₀))) = 0) (hd' : y.dots (y.regionOf (inl c₀)) = 0) :
    (ofSurface x : (of A : DisCob R ω) ⟶ of S) ≫ ofSurface y = 0 := by
  let F : x.Region ⊕ y.Region → Prop :=
    Sum.elim (fun r => r = x.regionOf (inr (inl c₀))) fun r => r = y.regionOf (inl c₀)
  have hF : ∀ a b, x.RegionJoined y a b → F a = F b := by
    rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    · refine propext ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : c = c₀ := inl_injective (inr_injective (hx _ h))
        rfl
      · obtain rfl : c = c₀ := inl_injective (hy _ h)
        rfl
    · exact m.elim isEmptyElim isEmptyElim
  let r : (x.comp y).Region := Quot.mk _ (inr (y.regionOf (inl c₀)))
  have hr : ∀ a, Quot.mk (x.RegionJoined y) a = r ↔ F a := by
    refine fun a => ⟨fun h => (congrArg (Quot.lift F hF) h).mpr rfl, fun h => ?_⟩
    rcases a with a | a
    · exact (congrArg (fun y => Quot.mk _ (inl y)) h).trans (Quot.sound (.inl ⟨c₀, rfl, rfl⟩))
    · exact congrArg (fun y => Quot.mk _ (inr y)) h
  refine (SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)).trans
    (ofSurface_eq_zero_of_sphere _ r (fun p h => ?_) ?_ ?_)
  · rcases p with c | c | ⟨z, b⟩
    · exact inl_ne_inr (hx _ ((hr _).1 h))
    · exact inr_ne_inl (hy _ ((hr _).1 h))
    · induction z using Quot.ind with | _ z => ?_
      rcases z with z | z
      · exact inr_ne_inl (inr_injective (hx _ ((hr _).1 h)))
      · exact inr_ne_inl (hy _ ((hr _).1 h))
  · refine (congrArg₂ (· - ·) ((fiberSum_elim _ _ _ _).trans (congrArg₂ (· + ·)
      (fiberSum_eq_single fun a => hr (inl a)) (fiberSum_eq_single fun a => hr (inr a))))
      (finsum_of_isEmpty _)).trans ?_
    rw [hex, hey]
    rfl
  · refine ((fiberSum_elim _ _ _ _).trans (congrArg₂ (· + ·)
      (fiberSum_eq_single fun a => hr (inl a)) (fiberSum_eq_single fun a => hr (inr a)))).trans ?_
    rw [hd, hd']

/-- The disc under the circle meets nothing else. -/
theorem regionOf_cap (e : ℕ) (p) (h : (cap c₀ e).regionOf p = (cap c₀ e).regionOf (inl c₀)) :
    p = inl c₀ := by
  have h₀ : (cap c₀ e).regionOf (inl c₀) = inr () :=
    congrArg (fun x => (capBeside _ e).regionOf (inl x)) (restIso_symm_self c₀)
  rw [h₀] at h
  rcases p with c | c | ⟨z, i⟩
  · by_contra hc
    have hc : c ≠ c₀ := fun e => hc (congrArg inl e)
    exact inl_ne_inr ((congrArg (fun x => (capBeside _ e).regionOf (inl x))
      (restIso_symm_of_ne hc)).symm.trans h)
  · exact absurd h inl_ne_inr
  · rcases z with z | z
    exacts [z.elim PEmpty.elim PEmpty.elim, z.elim]

/-- The disc over the circle meets nothing else. -/
theorem regionOf_cup (e : ℕ) (p)
    (h : (cup c₀ e).regionOf p = (cup c₀ e).regionOf (inr (inl c₀))) : p = inr (inl c₀) := by
  have h₀ : (cup c₀ e).regionOf (inr (inl c₀)) = none :=
    congrArg (fun x => (cupBeside _ e).regionOf (inr (inl x))) (restIso_symm_self c₀)
  rw [h₀] at h
  rcases p with c | c | ⟨z, i⟩
  · exact absurd h (Option.some_ne_none _)
  · by_contra hc
    have hc : c ≠ c₀ := fun e => hc (congrArg (fun c => inr (inl c)) e)
    exact Option.some_ne_none _ ((congrArg (fun x => (cupBeside _ e).regionOf (inr (inl x)))
      (restIso_symm_of_ne hc)).symm.trans h)
  · exact absurd h (Option.some_ne_none _)

/-- A surface vanishes with the disc under the circle if it has a disc without dots over it. -/
theorem comp_cap_eq_zero (x : DisorientedSurface A S)
    (hp : ∀ p, x.regionOf p = x.regionOf (inr (inl c₀)) → p = inr (inl c₀))
    (he : x.euler (x.regionOf (inr (inl c₀))) = 1)
    (hd : x.dots (x.regionOf (inr (inl c₀))) = 0) :
    (ofSurface x : (of A : DisCob R ω) ⟶ of S) ≫ ofSurface (cap c₀ 0) = 0 := by
  have h₀ : (cap c₀ 0).regionOf (inl c₀) = inr () :=
    congrArg (fun x => (capBeside _ 0).regionOf (inl x)) (restIso_symm_self c₀)
  exact comp_eq_zero_of_discs hp (regionOf_cap 0) he (by rw [h₀]; rfl) hd (by rw [h₀]; rfl)

/-- A surface that splits the circle from another one, closed by the disc, consists of cylinders. -/
theorem isCylinders_comp_cap {s : DisorientedSurface A S} (hs : s.Connects)
    (hd : ∀ r, s.dots r = 0) (hχ : s.eulerChar = -1) {c₁ : S.Circle} (hne : c₁ ≠ c₀)
    (h : s.upperComp (Quot.mk _ (inl c₀)) = s.upperComp (Quot.mk _ (inl c₁))) :
    (s.comp (cap c₀ 0)).IsCylinders where
  toConnects := connects_comp_of hs.upper (surjective_cap c₀ 0)
    (fun c => ⟨c, .inl rfl, hs.lower _⟩) (by
      rintro ⟨c | m | m⟩
      · by_cases hc : c = c₀
        · exact ⟨_, .inl (hc ▸ h), cap_lowerComp 0 hne⟩
        · exact ⟨_, .inl rfl, cap_lowerComp 0 hc⟩
      all_goals exact isEmptyElim m)
  dots := dots_comp hd (by rintro (r | r) <;> rfl)
  euler := by rw [eulerChar_comp, hχ, eulerChar_cap]; rfl

/-- The disc under a surface that merges the circle with another one leaves cylinders. -/
theorem isCylinders_cup_comp {t : DisorientedSurface S B} (ht : t.Connects)
    (hd : ∀ r, t.dots r = 0) (hχ : t.eulerChar = -1) {c₁ : S.Circle} (hne : c₁ ≠ c₀)
    (h : t.lowerComp (Quot.mk _ (inl c₀)) = t.lowerComp (Quot.mk _ (inl c₁))) :
    ((cup c₀ 0).comp t).IsCylinders where
  toConnects := connects_comp_of (surjective_cup c₀ 0) ht.lower (by
      rintro ⟨c | m | m⟩
      · by_cases hc : c = c₀
        · exact ⟨_, .inr (hc ▸ h), cup_upperComp 0 hne⟩
        · exact ⟨_, .inl rfl, cup_upperComp 0 hc⟩
      all_goals exact isEmptyElim m) (fun c => ⟨c, .inl rfl, ht.upper _⟩)
  dots := dots_comp (by rintro (_ | r) <;> rfl) hd
  euler := by rw [eulerChar_comp, hχ, eulerChar_cup]; rfl

/-- Circles without marks have a potential. -/
theorem hasPotential_of_isEmpty (T : DisorientedSmoothing) [IsEmpty T.Source] [IsEmpty T.Sink] :
    HasPotential T :=
  ⟨fun _ => 0, fun m => m.elim isEmptyElim isEmptyElim, fun y => isEmptyElim y.1⟩

/-- **The circles split between two surfaces**, one that splits a circle from another and one that
merges it with another. -/
theorem exists_split (hA : HasPotential A) (hB : HasPotential B) {s : DisorientedSurface A S}
    {t : DisorientedSurface S B} (hs : s.Connects) (hsd : ∀ r, s.dots r = 0)
    (hsχ : s.eulerChar = -1) (ht : t.Connects) (htd : ∀ r, t.dots r = 0) (htχ : t.eulerChar = -1)
    {c₁ c₂ : S.Circle}
    (h₁ : c₁ ≠ c₀) (hs₁ : s.upperComp (Quot.mk _ (inl c₀)) = s.upperComp (Quot.mk _ (inl c₁)))
    (h₂ : c₂ ≠ c₀) (ht₂ : t.lowerComp (Quot.mk _ (inl c₀)) = t.lowerComp (Quot.mk _ (inl c₂))) :
    ∃ (k : (of S : DisCob R ω) ⟶ of A) (l : of B ⟶ of S),
      ofSurface s ≫ k = 𝟙 _ ∧ l ≫ ofSurface t = 𝟙 _ ∧
        (∀ {X} (x : X ⟶ of S), x ≫ ofSurface (cap c₀ 0) = 0 → x ≫ k = 0) ∧
          ∀ s' : of A ⟶ of S, s' ≫ ofSurface t = 0 → s' ≫ k = 𝟙 _ →
            k ≫ s' + ofSurface t ≫ l = 𝟙 _ := by
  have : IsEmpty (Rest c₀).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (Rest c₀).Sink := inferInstanceAs (IsEmpty PEmpty)
  let p : (of S : DisCob R ω) ⟶ _ := ofSurface (cap c₀ 0)
  let q : _ ⟶ (of S : DisCob R ω) := ofSurface (cup c₀ 0)
  let σ : (of A : DisCob R ω) ⟶ _ := ofSurface s
  let τ : (of S : DisCob R ω) ⟶ _ := ofSurface t
  have hφ : IsIso (σ ≫ p) := by
    have := (isCylinders_comp_cap hs hsd hsχ h₁ hs₁).isIso (R := R) (ω := ω) hA (hasPotential_of_isEmpty _)
    rwa [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
  have hψ : IsIso (q ≫ τ) := by
    have := (isCylinders_cup_comp ht htd htχ h₂ ht₂).isIso (R := R) (ω := ω)
      (hasPotential_of_isEmpty _) hB
    rwa [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _)] at this
  refine ⟨p ≫ inv (σ ≫ p), inv (q ≫ τ) ≫ q, ?_, ?_, fun x hx => ?_, fun s' hs' hk => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (σ ≫ p))
  · exact (Category.assoc _ _ _).trans (IsIso.inv_hom_id (q ≫ τ))
  · rw [← Category.assoc, hx, Limits.zero_comp]
  · let e := 𝟙 (of S) - τ ≫ inv (q ≫ τ) ≫ q
    have hq : q ≫ e = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← Category.assoc,
        IsIso.hom_inv_id, Category.id_comp, sub_self]
    have he : e = p ≫ ofSurface (cup c₀ 1) ≫ e := by
      conv_lhs => rw [← Category.id_comp e, id_eq c₀]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      exact (congrArg (fun y => _ + _ ≫ y) hq).trans (by rw [Limits.comp_zero, add_zero])
    have hs'' : s' ≫ e = s' := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hs', Limits.zero_comp, sub_zero]
    have hke : (p ≫ inv (σ ≫ p)) ≫ s' = e := by
      have h : (p ≫ inv (σ ≫ p)) ≫ (σ ≫ p) ≫ ofSurface (cup c₀ 1) ≫ e = e := by
        rw [← Category.assoc, Category.assoc p, IsIso.inv_hom_id, Category.comp_id, ← he]
      rw [← hs'', ← h, ← Category.assoc s', hk, Category.id_comp]
    rw [hke, sub_add_cancel]

end CircleSplit

end ClarkMorrisonWalker
