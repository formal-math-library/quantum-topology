/-
Shrinking the paths of a system of arcs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcSystems

/-!
# Paths in systems of arcs

If some of the arcs of a closed system form paths, the circles are those of the system with one
arc for each path.

* `GlFoam.arcCircleCount_contract`: the statement.
-/

namespace GlFoam

variable {V E F P : Type*}

/-- The points joined by one arc of a family. -/
def ArcStep (s t : E → V) (v w : V) : Prop :=
  ∃ e, s e = v ∧ t e = w

/-- Along arcs of which at most one starts and one ends at a point two points are joined only if
one leads to the other. -/
theorem reflTransGen_or_of_eqvGen {s t : E → V} (hs : Function.Injective s)
    (ht : Function.Injective t) {v w : V} (h : Relation.EqvGen (ArcStep s t) v w) :
    Relation.ReflTransGen (ArcStep s t) v w ∨ Relation.ReflTransGen (ArcStep s t) w v := by
  induction h with
  | rel v w h => exact Or.inl (.single h)
  | refl v => exact Or.inl .refl
  | symm v w _ ih => exact ih.symm
  | trans u v w huv hvw ih₁ ih₂ =>
    clear huv hvw
    have unique : ∀ {a b b'}, ArcStep s t a b → ArcStep s t a b' → b = b' := by
      rintro a b b' ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
      rw [hs (he.trans he'.symm)]
    have unique' : ∀ {a a' b}, ArcStep s t a b → ArcStep s t a' b → a = a' := by
      rintro a a' b ⟨e, rfl, he⟩ ⟨e', rfl, he'⟩
      rw [ht (he.trans he'.symm)]
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · induction h₁ with
      | refl => exact Or.inr h₂
      | @tail a b ha hab ih =>
        rcases h₂.cases_tail with rfl | ⟨d, hd, hdb⟩
        · exact Or.inl (ha.tail hab)
        · obtain rfl := unique' hdb hab
          exact ih hd
    · induction h₁ using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl h₂
      | @head a b hab hb ih =>
        rcases h₂.cases_head with rfl | ⟨d, had, hd⟩
        · exact Or.inr (Relation.ReflTransGen.head hab hb)
        · obtain rfl := unique hab had
          exact ih hd
    · exact Or.inr (h₂.trans h₁)

/-- Two joined points at which no arc ends are one. -/
theorem eq_of_eqvGen_of_source {s t : E → V} (hs : Function.Injective s)
    (ht : Function.Injective t) {v w : V} (h : Relation.EqvGen (ArcStep s t) v w)
    (hv : ∀ e, t e ≠ v) (hw : ∀ e, t e ≠ w) : v = w := by
  rcases reflTransGen_or_of_eqvGen hs ht h with h' | h'
  · rcases h'.cases_tail with rfl | ⟨d, -, e, -, he⟩
    · rfl
    · exact absurd he (hw e)
  · rcases h'.cases_tail with rfl | ⟨d, -, e, -, he⟩
    · rfl
    · exact absurd he (hv e)

/-- The circles of a system are the classes of its points. -/
theorem IsArcSystem.quot_eq_iff {s t : E → V} (h : IsArcSystem s t) (e e' : E) :
    Quot.mk (fun e e' => t e = s e') e = Quot.mk _ e' ↔
      Relation.EqvGen (ArcStep s t) (s e) (s e') := by
  constructor
  · intro he
    have := Quot.eqvGen_exact he
    induction this with
    | rel a b hab => exact .rel _ _ ⟨a, rfl, hab⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact (ih (Quot.eqvGen_sound (by assumption))).symm _ _
    | trans a b c h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ (Quot.eqvGen_sound h₁)).trans _ _ _ (ih₂ (Quot.eqvGen_sound h₂))
  · intro he
    let g : V → Option (Quot fun e e' : E => t e = s e') :=
      Function.extend s (fun e => some (Quot.mk _ e)) fun _ => none
    have hg : ∀ e, g (s e) = some (Quot.mk _ e) := fun e => h.start_injective.extend_apply _ _ e
    have key : ∀ {v w}, Relation.EqvGen (ArcStep s t) v w → g v = g w := by
      intro v w hvw
      induction hvw with
      | rel v w hvw =>
        obtain ⟨a, rfl, rfl⟩ := hvw
        obtain ⟨b, hb⟩ := h.exists_next a
        rw [← hb, hg, hg]
        exact congrArg some (Quot.sound hb.symm)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact Option.some.inj ((hg e).symm.trans ((key he).trans (hg e')))

/-- **Contraction.**  If the arcs `sI`, `tI` form the paths from `sP p` to `tP p`, the circles
that they make with further arcs are those of the paths with these arcs. -/
theorem arcCircleCount_contract [Finite F] [Finite P] {sI tI : E → V} {sR tR : F → V}
    {sP tP : P → V}
    (hfine : IsArcSystem (Sum.elim sI sR) (Sum.elim tI tR))
    (hP : IsArcSystem (Sum.elim sP sR) (Sum.elim tP tR))
    (hpath : ∀ p, Relation.EqvGen (ArcStep sI tI) (sP p) (tP p))
    (hsrc : ∀ p e, tI e ≠ sP p) (hsink : ∀ p e, sI e ≠ tP p)
    (hloop : ∀ p, sP p ≠ tP p)
    (hall : ∀ e, ∃ p, Relation.EqvGen (ArcStep sI tI) (sI e) (sP p)) :
    arcCircleCount (Sum.elim sI sR) (Sum.elim tI tR) =
      arcCircleCount (Sum.elim sP sR) (Sum.elim tP tR) := by
  classical
  have hsI : Function.Injective sI := hfine.start_injective.comp Sum.inl_injective
  have htI : Function.Injective tI := hfine.end_injective.comp Sum.inl_injective
  have hsP : Function.Injective sP := hP.start_injective.comp Sum.inl_injective
  have hmapF : ∀ {v w}, Relation.EqvGen (ArcStep sI tI) v w →
      Relation.EqvGen (ArcStep (Sum.elim sI sR) (Sum.elim tI tR)) v w := by
    intro v w h
    induction h with
    | rel v w h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact .rel _ _ ⟨Sum.inl e, rfl, rfl⟩
    | refl v => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  -- a point on a path goes to the start of the path
  let π : V → V := fun v =>
    if hv : ∃ p, Relation.EqvGen (ArcStep sI tI) v (sP p) then sP hv.choose else v
  have hπ : ∀ {v p}, Relation.EqvGen (ArcStep sI tI) v (sP p) → π v = sP p := by
    intro v p hv
    have hex : ∃ q, Relation.EqvGen (ArcStep sI tI) v (sP q) := ⟨p, hv⟩
    simp only [π, dif_pos hex]
    exact congrArg sP (hsP (eq_of_eqvGen_of_source hsI htI
      ((hex.choose_spec.symm _ _).trans _ _ _ hv) (hsrc _) (hsrc _)))
  let G := ArcStep (Sum.elim sP sR) (Sum.elim tP tR)
  -- an end of a further arc stays in its class
  have hπR : ∀ v, (∃ f, sR f = v ∨ tR f = v) → Relation.EqvGen G (π v) v := by
    intro v hv
    by_cases hex : ∃ p, Relation.EqvGen (ArcStep sI tI) v (sP p)
    · obtain ⟨p, hp⟩ := hex
      rw [hπ hp]
      rcases reflTransGen_or_of_eqvGen hsI htI hp with h' | h'
      · rcases h'.cases_tail with h'' | ⟨d, -, e, -, he⟩
        · rw [h'']; exact .refl _
        · exact absurd he (hsrc p e)
      · rcases h'.cases_tail with h'' | ⟨d, -, e, hd, he⟩
        · rw [h'']; exact .refl _
        · -- `v` is an end of the path
          have hne : ∀ e', sI e' ≠ v := fun e' he' => by
            obtain ⟨f, hf | hf⟩ := hv
            · exact absurd (hfine.start_injective (a₁ := Sum.inl e') (a₂ := Sum.inr f)
                (he'.trans hf.symm)) (by simp)
            · exact absurd (hfine.end_injective (a₁ := Sum.inl e) (a₂ := Sum.inr f)
                (he.trans hf.symm)) (by simp)
          have hv' : v = tP p := by
            rcases reflTransGen_or_of_eqvGen hsI htI (hp.trans _ _ _ (hpath p)) with k | k
            · rcases k.cases_head with k' | ⟨d, ⟨e', he', -⟩, -⟩
              · exact k'
              · exact absurd he' (hne e')
            · rcases k.cases_head with k' | ⟨d, ⟨e', he', -⟩, -⟩
              · exact k'.symm
              · exact absurd he' (hsink p e')
          rw [hv']
          exact .rel _ _ ⟨Sum.inl p, rfl, rfl⟩
    · simp only [π, dif_neg hex]
      exact .refl _
  have hback : ∀ {v w}, Relation.EqvGen (ArcStep (Sum.elim sI sR) (Sum.elim tI tR)) v w →
      Relation.EqvGen G (π v) (π w) := by
    intro v w h
    induction h with
    | rel v w h =>
      obtain ⟨e | f, rfl, rfl⟩ := h
      · obtain ⟨p, hp⟩ := hall e
        have hp' : Relation.EqvGen (ArcStep sI tI) (tI e) (sP p) :=
          ((Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩).symm _ _).trans _ _ _ hp
        show Relation.EqvGen G (π (sI e)) (π (tI e))
        rw [hπ hp, hπ hp']
        exact .refl _
      · exact ((hπR _ ⟨f, Or.inl rfl⟩).trans _ _ _ (.rel _ _ ⟨Sum.inr f, rfl, rfl⟩)).trans _ _ _
          ((hπR _ ⟨f, Or.inr rfl⟩).symm _ _)
    | refl v => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  have hfwd : ∀ {v w}, Relation.EqvGen G v w →
      Relation.EqvGen (ArcStep (Sum.elim sI sR) (Sum.elim tI tR)) v w := by
    intro v w h
    induction h with
    | rel v w h =>
      obtain ⟨p | f, rfl, rfl⟩ := h
      · exact hmapF (hpath p)
      · exact .rel _ _ ⟨Sum.inr f, rfl, rfl⟩
    | refl v => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  -- every path starts with an arc
  have hstart : ∀ x, ∃ y, Sum.elim sI sR y = Sum.elim sP sR x := by
    rintro (p | f)
    · obtain ⟨x, hx⟩ := hP.exists_prev (Sum.inl p)
      rcases x with q | f
      · rcases reflTransGen_or_of_eqvGen hsI htI (hpath p) with m | m
        · rcases m.cases_head with m' | ⟨d, ⟨e, he, -⟩, -⟩
          · exact absurd m' (hloop p)
          · exact ⟨Sum.inl e, he⟩
        · rcases m.cases_tail with m' | ⟨d, -, e, -, he⟩
          · exact absurd m' (hloop p)
          · exact absurd he (hsrc p e)
      · obtain ⟨z, hz⟩ := hfine.exists_next (Sum.inr f)
        exact ⟨z, hz.trans hx⟩
    · exact ⟨Sum.inr f, rfl⟩
  choose φ hφ using hstart
  refine (Nat.card_eq_of_bijective
    (Quot.lift (fun x => Quot.mk _ (φ x)) fun x y hxy => ?_) ⟨?_, ?_⟩).symm
  · rw [hfine.quot_eq_iff, hφ, hφ]
    exact hfwd ((hP.quot_eq_iff x y).1 (Quot.sound hxy))
  · intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        intro h
        simp only [hfine.quot_eq_iff, hφ] at h
        rw [hP.quot_eq_iff]
        have := hback h
        have fix : ∀ x, Relation.EqvGen G (π (Sum.elim sP sR x)) (Sum.elim sP sR x) := by
          rintro (p | f)
          · simp only [Sum.elim_inl]; rw [hπ (.refl _)]; exact .refl _
          · exact hπR _ ⟨f, Or.inl rfl⟩
        exact (((fix x).symm _ _).trans _ _ _ this).trans _ _ _ (fix y)
  · intro a
    induction a using Quot.ind with
    | mk y =>
      rcases y with e | f
      · obtain ⟨p, hp⟩ := hall e
        refine ⟨Quot.mk _ (Sum.inl p), ?_⟩
        simp only [hfine.quot_eq_iff, hφ]
        exact hmapF (hp.symm _ _)
      · refine ⟨Quot.mk _ (Sum.inr f), ?_⟩
        simp only [hfine.quot_eq_iff, hφ]
        exact .refl _

end GlFoam
