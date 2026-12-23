import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.Translation

/-!
# Maps of torsors with given values on a section

A torsor with a section is trivial, so a map out of it over a map of bases is fixed by its value
on the section, which may be any lift of the map of bases.

## Main results

* `LanglandsTheory.exists_mapOver_of_section`: existence.
* `LanglandsTheory.mapOver_ext_of_section`: uniqueness.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace LanglandsTheory

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' W : Over B} {Q : SchemeTorsor G Y'}
  {P : SchemeTorsor G Y} {f : Y' ⟶ Y}

/-- A point of a torsor with a section is the section at its base point moved by a point of the
group. -/
theorem exists_eq_lift_act (t : Y' ⟶ Q.tot) (ht : t ≫ Q.proj = 𝟙 Y') (x : W ⟶ Q.tot) :
    ∃ g : W ⟶ G, lift (x ≫ Q.proj ≫ t) g ≫ Q.act = x := by
  let l := Q.isPullback.lift x (x ≫ Q.proj ≫ t)
    (by rw [Category.assoc, Category.assoc, ht, Category.comp_id])
  refine ⟨l ≫ snd Q.tot G, ?_⟩
  have hl : lift (x ≫ Q.proj ≫ t) (l ≫ snd Q.tot G) = l := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact (Q.isPullback.lift_snd _ _ _).symm
    · rw [lift_snd]
  rw [hl]
  exact Q.isPullback.lift_fst _ _ _

/-- Maps of torsors with one value on a section are equal. -/
theorem mapOver_ext_of_section {m m' : SchemeTorsor.MapOver f Q P} (t : Y' ⟶ Q.tot)
    (ht : t ≫ Q.proj = 𝟙 Y') (h : t ≫ m.hom = t ≫ m'.hom) : m = m' := by
  refine SchemeTorsor.MapOver.ext ?_
  obtain ⟨g, hg⟩ := exists_eq_lift_act t ht (𝟙 Q.tot)
  rw [← Category.id_comp m.hom, ← Category.id_comp m'.hom, ← hg, Category.assoc, Category.assoc,
    m.act_hom, m'.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_fst_assoc,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, h]

/-- There is a map of torsors with any given value on a section over the map of bases. -/
theorem exists_mapOver_of_section (t : Y' ⟶ Q.tot) (ht : t ≫ Q.proj = 𝟙 Y') (s : Y' ⟶ P.tot)
    (hs : s ≫ P.proj = f) : ∃ m : SchemeTorsor.MapOver f Q P, t ≫ m.hom = s := by
  obtain ⟨g, hg⟩ := exists_eq_lift_act t ht (𝟙 Q.tot)
  rw [Category.id_comp] at hg
  let m := lift (Q.proj ≫ s) g ≫ P.act
  have hm : ∀ {T : Over B} (a : T ⟶ Q.tot) (γ : T ⟶ G), lift (a ≫ Q.proj ≫ t) γ ≫ Q.act = a →
      a ≫ m = lift (a ≫ Q.proj ≫ s) γ ≫ P.act := by
    intro T a γ ha
    have e : a ≫ g = γ := by
      refine Q.eq_of_lift_act_eq (a := a ≫ Q.proj ≫ t) (Eq.trans ?_ ha.symm)
      have := congrArg (a ≫ ·) hg
      rwa [comp_lift_assoc, Category.comp_id] at this
    rw [comp_lift_assoc, e]
  have hproj : m ≫ P.proj = Q.proj ≫ f := by
    rw [Category.assoc, SchemeTorsor.act, P.act_proj, lift_fst_assoc, Category.assoc, hs]
  have hact : Q.act ≫ m = lift (fst Q.tot G ≫ m) (snd Q.tot G) ≫ P.act := by
    rw [hm Q.act ((fst Q.tot G ≫ g) * snd Q.tot G) ?_]
    · rw [P.action.act_mul, comp_lift_assoc, ← Category.assoc Q.act Q.proj, SchemeTorsor.act,
        Q.act_proj, Category.assoc]
    · rw [Q.action.act_mul]
      have := congrArg (fst Q.tot G ≫ ·) hg
      rw [comp_lift_assoc, Category.comp_id] at this
      rw [← Category.assoc Q.act Q.proj, SchemeTorsor.act, Q.act_proj, Category.assoc, this,
        lift_fst_snd, Category.id_comp]
  have key : ∀ {T : Over B} (b : T ⟶ Y') (γ : T ⟶ G),
      (lift (b ≫ t) γ ≫ Q.act) ≫ m = lift (b ≫ s) γ ≫ P.act := by
    intro T b γ
    have e : (lift (b ≫ t) γ ≫ Q.act) ≫ Q.proj = b := by
      rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc, Category.assoc, ht,
        Category.comp_id]
    rw [hm (lift (b ≫ t) γ ≫ Q.act) γ (by rw [← Category.assoc _ Q.proj, e]),
      ← Category.assoc _ Q.proj, e]
  refine ⟨{ hom := m, isPullback := ⟨⟨hproj⟩, ⟨PullbackCone.IsLimit.mk _ (fun c =>
      lift (c.snd ≫ t) ((P.isPullback.lift c.fst (c.snd ≫ s)
        (by rw [Category.assoc, hs, c.condition])) ≫ snd P.tot G) ≫ Q.act) (fun c => ?_)
      (fun c => ?_) fun c x h₁ h₂ => ?_⟩⟩, act_hom := hact }, ?_⟩
  · rw [key]
    let l := P.isPullback.lift c.fst (c.snd ≫ s) (by rw [Category.assoc, hs, c.condition])
    have hl : lift (c.snd ≫ s) (l ≫ snd P.tot G) = l := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact (P.isPullback.lift_snd _ _ _).symm
      · rw [lift_snd]
    rw [hl]
    exact P.isPullback.lift_fst _ _ _
  · rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc, Category.assoc, ht,
      Category.comp_id]
  · obtain ⟨γ, hγ⟩ := exists_eq_lift_act t ht x
    have h₂' : x ≫ Q.proj = c.snd := h₂
    rw [reassoc_of% h₂'] at hγ
    have h₁' : x ≫ m = c.fst := h₁
    rw [← hγ, key] at h₁'
    let l := P.isPullback.lift c.fst (c.snd ≫ s) (by rw [Category.assoc, hs, c.condition])
    have hl : l = lift (c.snd ≫ s) γ := P.isPullback.hom_ext
      ((P.isPullback.lift_fst _ _ _).trans h₁'.symm)
      ((P.isPullback.lift_snd _ _ _).trans (lift_fst _ _).symm)
    rw [show P.isPullback.lift c.fst (c.snd ≫ s) _ ≫ snd P.tot G = γ from by
      rw [show P.isPullback.lift c.fst (c.snd ≫ s) _ = l from rfl, hl, lift_snd], hγ]
  · have := key (𝟙 Y') (1 : Y' ⟶ G)
    rwa [Category.id_comp, Category.id_comp, SchemeTorsor.act, Q.action.act_one_point,
      P.action.act_one_point] at this

end LanglandsTheory

end
