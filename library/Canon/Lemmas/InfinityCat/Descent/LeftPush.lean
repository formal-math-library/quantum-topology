import Canon.Lemmas.InfinityCat.Descent.ArrowsLeftFibration
import Canon.Lemmas.InfinityCat.Descent.PairingSections

/-!
# Pushing families of arrows out of a section

Let `E ⟶ A ⊗ I` be a left fibration and `β : Δ[1] ⊗ I ⟶ I` a transformation out of the identity.
A family in `E` over parameters `(a, t)` is transported to one over `(a, β t)`.  For the vertical
arrows out of a coCartesian section `d` into a family `ev` of sections, with `β` ending at
`add ≫ γ`, the end is a family of arrows out of the restriction of `d` along `γ` (compare Lurie,
*Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_push`, `InfinityCat.exists_push'`: transport along the transformation.
* `InfinityCat.vertArrows.exists_transfer`: families of arrows over the new parameters.
* `InfinityCat.vertArrows.isFibrewiseInitialOver_restrict`: initial vertices stay initial under
  reindexing.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A A' E I K S T T₀ X : SSet.{u}}

/-- The parameters traced by the transformation. -/
abbrev pushBase (β : Δ[1] ⊗ I ⟶ I) (a : T ⟶ A) (t : T ⟶ I) : Δ[1] ⊗ T ⟶ A ⊗ I :=
  lift (snd _ _ ≫ a) ((Δ[1] : SSet.{u}) ◁ t ≫ β)

/-- The end of the traced parameters. -/
theorem endIncl_one_pushBase {β : Δ[1] ⊗ I ⟶ I} {δ : I ⟶ I} (hβ : endIncl 1 I ≫ β = δ)
    (a : T ⟶ A) (t : T ⟶ I) : endIncl 1 T ≫ pushBase β a t = lift a (t ≫ δ) := by
  rw [comp_lift, lift_snd_assoc, Category.id_comp, ← endIncl_naturality_assoc, hβ]

/-- The start of the traced parameters. -/
theorem endIncl_zero_pushBase {β : Δ[1] ⊗ I ⟶ I} (hβ : endIncl 0 I ≫ β = 𝟙 I)
    (a : T ⟶ A) (t : T ⟶ I) : endIncl 0 T ≫ pushBase β a t = lift a t := by
  rw [comp_lift, lift_snd_assoc, Category.id_comp, ← endIncl_naturality_assoc, hβ,
    Category.comp_id]

/-- Families are pushed along a transformation, with prescribed values on a subobject. -/
theorem exists_push {q : E ⟶ A ⊗ I} (hq : leftFibrations q) {β : Δ[1] ⊗ I ⟶ I}
    (hβ : endIncl 0 I ≫ β = 𝟙 I) (m : T ⟶ E) (a : T ⟶ A) (t : T ⟶ I) (hm : m ≫ q = lift a t)
    (i : T₀ ⟶ T) [Mono i] (c : Δ[1] ⊗ T₀ ⟶ E)
    (hc : c ≫ q = (Δ[1] : SSet.{u}) ◁ i ≫ pushBase β a t) (hc₀ : endIncl 0 T₀ ≫ c = i ≫ m) :
    ∃ l : Δ[1] ⊗ T ⟶ E, l ≫ q = pushBase β a t ∧ endIncl 0 T ≫ l = m ∧
      (Δ[1] : SSet.{u}) ◁ i ≫ l = c := by
  let iso : T₀ ≅ (Subcomplex.range i : SSet.{u}) := asIso (Subcomplex.toRange i)
  have hiso : iso.hom ≫ (Subcomplex.range i).ι = i := Subcomplex.toRange_ι _
  have hinv : iso.inv ≫ i = (Subcomplex.range i).ι := by
    rw [Iso.inv_comp_eq, hiso]
  obtain ⟨l, hlq, hl₀, hlc⟩ := exists_lift_of_start hq (Subcomplex.range i) (pushBase β a t) m
    ((Δ[1] : SSet.{u}) ◁ iso.inv ≫ c) (by rw [hm, endIncl_zero_pushBase hβ])
    (by rw [Category.assoc, hc, ← whiskerLeft_comp_assoc, hinv])
    (by rw [← endIncl_naturality_assoc, hc₀, reassoc_of% hinv])
  exact ⟨l, hlq, hl₀, by
    rw [← hiso, whiskerLeft_comp_assoc, hlc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp]⟩

/-- Families are pushed along a transformation. -/
theorem exists_push' {q : E ⟶ A ⊗ I} (hq : leftFibrations q) {β : Δ[1] ⊗ I ⟶ I}
    (hβ : endIncl 0 I ≫ β = 𝟙 I) (m : T ⟶ E) (a : T ⟶ A) (t : T ⟶ I) (hm : m ≫ q = lift a t) :
    ∃ l : Δ[1] ⊗ T ⟶ E, l ≫ q = pushBase β a t ∧ endIncl 0 T ≫ l = m := by
  obtain ⟨l, hl, hl₀, -⟩ := exists_push hq hβ m a t hm (⊥ : T.Subcomplex).ι
    (fromProdBot Δ[1] T E) (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
      fun x => x.2.2.elim))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim))
  exact ⟨l, hl, hl₀⟩

namespace vertArrows

variable {p : X ⟶ S} {ι : I ⟶ S} [Mono ι] {ev : A ⊗ I ⟶ X} {d : I ⟶ X}

/-- The parameter of the source of a family of arrows out of a section is that of its target. -/
theorem π₀_eq_comp_snd (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι)
    (m : T ⟶ vertArrows p d ev) :
    m ≫ π₀ p d ev = m ≫ π₁ p d ev ≫ snd A I := by
  have h := π₁_comp_proj m
  rw [hd, hev] at h
  refine (cancel_mono ι).1 ?_
  simp only [Category.assoc]
  exact h.symm

/-- A family of arrows whose parameters come from `K` is one of arrows out of the restricted
section. -/
theorem exists_transfer (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) {γ : K ⟶ I}
    {ev' : A' ⊗ K ⟶ X} {res : A ⟶ A'} (hres : res ▷ K ≫ ev' = A ◁ γ ≫ ev)
    (m : T ⟶ vertArrows p d ev) (a : T ⟶ A) (t : T ⟶ K)
    (hm : m ≫ π₁ p d ev = lift a (t ≫ γ)) :
    ∃ m' : T ⟶ vertArrows p (γ ≫ d) ev', m' ≫ π₀ p (γ ≫ d) ev' = t ∧
      m' ≫ π₁ p (γ ≫ d) ev' = lift (a ≫ res) t ∧ arrow m' = arrow m := by
  have h₀ : m ≫ π₀ p d ev = t ≫ γ := by
    rw [π₀_eq_comp_snd hev hd, reassoc_of% hm, lift_snd]
  refine exists_lift _ _ _ ?_ ?_ ?_
  · rw [endIncl_zero_arrow, reassoc_of% h₀]
  · rw [endIncl_one_arrow, reassoc_of% hm,
      show lift (a ≫ res) t = lift a t ≫ res ▷ K by rw [lift_whiskerRight], Category.assoc, hres,
      lift_whiskerLeft_assoc]
  · rw [arrow_comp_proj, reassoc_of% h₀, Category.assoc]

/-- A vertex whose image is initial in its fibre after reindexing along a monomorphism is initial
in its fibre. -/
theorem isFibrewiseInitialOver_restrict {J : SSet.{u}} (hev : ev ≫ p = snd A I ≫ ι)
    (hd : d ≫ p = ι) (c : J ⟶ I) [Mono c] (z : Δ[0] ⟶ vertArrows p (c ≫ d) (A ◁ c ≫ ev))
    (z' : Δ[0] ⟶ vertArrows p d ev) (a : Δ[0] ⟶ A) (t : Δ[0] ⟶ J)
    (hz : z ≫ π₁ p (c ≫ d) (A ◁ c ≫ ev) = lift a t) (hz' : z' ≫ π₁ p d ev = lift a (t ≫ c))
    (hza : arrow z' = arrow z)
    (hinit : IsFibrewiseInitialOver (π₁ p d ev ≫ snd A I) (𝟙 I)
      (z'.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsFibrewiseInitialOver (π₁ p (c ≫ d) (A ◁ c ≫ ev) ≫ snd A J) (𝟙 J)
      (z.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have : Mono (A ◁ c) := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun _ _ h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (c.app d)).1 inferInstance (congrArg Prod.snd h :))
  have hevJ : (A ◁ c ≫ ev) ≫ p = snd A J ≫ c ≫ ι := by
    rw [Category.assoc, hev, whiskerLeft_snd_assoc]
  have hdJ : (c ≫ d) ≫ p = c ≫ ι := by rw [Category.assoc, hd]
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := p) (f₀ := d) (f₁ := ev)
    (π₀ p (c ≫ d) (A ◁ c ≫ ev) ≫ c) (π₁ p (c ≫ d) (A ◁ c ≫ ev) ≫ A ◁ c)
    (arrow (𝟙 (vertArrows p (c ≫ d) (A ◁ c ≫ ev))))
    (by rw [endIncl_zero_arrow, Category.id_comp, Category.assoc])
    (by rw [endIncl_one_arrow, Category.id_comp, Category.assoc])
    (by rw [arrow_comp_proj, Category.id_comp]; simp only [Category.assoc])
  have hzm : z ≫ m = z' := by
    refine hom_ext ?_ ?_ ?_
    · rw [π₀_eq_comp_snd hev hd, π₀_eq_comp_snd hev hd, Category.assoc, reassoc_of% hm₁,
        whiskerLeft_snd, reassoc_of% hz, lift_snd_assoc, reassoc_of% hz', lift_snd]
    · rw [Category.assoc, hm₁, reassoc_of% hz, hz', lift_whiskerLeft]
    · rw [arrow_comp, hma, ← arrow_comp, Category.comp_id, hza]
  intro n σ τ hστ hσ hτ
  have hval : (π₁ p d ev ≫ snd A I).app _ (z'.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      c.app _ ((π₁ p (c ≫ d) (A ◁ c ≫ ev) ≫ snd A J).app _
        (z.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
    have h : z' ≫ π₁ p d ev ≫ snd A I = (z ≫ π₁ p (c ≫ d) (A ◁ c ≫ ev) ≫ snd A J) ≫ c := by
      rw [reassoc_of% hz', lift_snd, reassoc_of% hz, lift_snd]
    exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ I => f.app _ (stdSimplex.obj₀Equiv.symm 0)) h
  obtain ⟨l', hl'σ, hl'τ⟩ := hinit n (σ ≫ m) (τ ≫ c)
    (by rw [Category.assoc, reassoc_of% hm₁, whiskerLeft_snd, reassoc_of% hστ])
    (by rw [← hzm]; exact congrArg (m.app _) hσ)
    (by
      rw [Category.comp_id] at hτ ⊢
      rw [hτ, const_comp]
      exact congrArg SSet.const hval.symm)
  have hl₀ : l' ≫ π₀ p d ev = τ ≫ c := by rw [π₀_eq_comp_snd hev hd, hl'τ]
  have hl₁ : l' ≫ π₁ p d ev = lift (l' ≫ π₁ p d ev ≫ fst A I) τ ≫ A ◁ c := by
    rw [lift_whiskerLeft]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, hl'τ]
  obtain ⟨l, hl₀', hl₁', hla⟩ := exists_lift (q := p) (f₀ := c ≫ d) (f₁ := A ◁ c ≫ ev) τ
    (lift (l' ≫ π₁ p d ev ≫ fst A I) τ) (arrow l')
    (by rw [endIncl_zero_arrow, reassoc_of% hl₀])
    (by rw [endIncl_one_arrow, reassoc_of% hl₁])
    (by rw [arrow_comp_proj, reassoc_of% hl₀, Category.assoc])
  refine ⟨l, hom_ext ?_ ?_ ?_, by rw [reassoc_of% hl₁', lift_snd]⟩
  · rw [Category.assoc, hl₀', π₀_eq_comp_snd hevJ hdJ, hστ]
  · rw [Category.assoc, hl₁', ← cancel_mono (A ◁ c), Category.assoc, ← hl₁, reassoc_of% hl'σ,
      hm₁, Category.assoc]
  · rw [arrow_comp, hla, ← arrow_comp, hl'σ, arrow_comp, hma, ← arrow_comp, Category.comp_id]

end vertArrows

end InfinityCat
