import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowGood
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows from homotopy classes, and in fibres

A functor that preserves small limits has a universal arrow out of an object as soon as one arrow
maps to all others.  So an arrow is universal if it is so up to homotopy.

Let `q : X ⟶ S` be an inner fibration, `G : X ⟶ C` a functor and `d` an object of the fibre over
`s`.  If the pair of the identity of `s` and an arrow `t ⟶ G d` is universal for `(q, G)`, then
`t ⟶ G d` is universal for the restriction of `G` to the fibre.

## Main results

* `InfinityCat.IsUniversalArrow.of_homotopyClasses`: universality up to homotopy.
* `InfinityCat.IsUniversalArrow.fibre_of_pair`: universality in a fibre.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

section classes

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}

/-- **Universality up to homotopy.**  Let `G` preserve small limits, out of a quasicategory that has
them.  If all arrows from `c` to values of `G` factor up to homotopy through an arrow `c ⟶ G d`, and
only the identity of `d` fixes it, then it is universal. -/
theorem IsUniversalArrow.of_homotopyClasses (hC : HasSmallFillers.{w} C)
    (hD : HasSmallFillers.{w} D) (hlim : HasSmallLimits.{w} D) (hG : PreservesSmallLimits.{w} G)
    {e : Edge c (G.app _ d)}
    (hE : ∀ (x : D _⦋0⦌) (a : Edge c (G.app _ x)), ∃ φ : Edge d x,
      homotopyHom e ≫ homotopyHom (φ.map G) = homotopyHom a)
    (hU : ∀ φ : Edge d d, homotopyHom e ≫ homotopyHom (φ.map G) = homotopyHom e →
      homotopyHom φ = 𝟙 _) : IsUniversalArrow G e := by
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_of_weaklyInitial hC hD hlim hG
    {underObjects.ofEdge e} fun x => by
      obtain ⟨y, a, rfl⟩ := underObjects.exists_ofEdge_eq x
      obtain ⟨φ, hφ⟩ := hE y a
      exact ⟨_, rfl, underObjects.nonempty_edge_ofEdge e a φ hφ⟩
  obtain ⟨y, η, rfl⟩ := underObjects.exists_ofEdge_eq v
  have hη := underObjects.isUniversalArrow_of_isStronglyInitial hv
  let H := mapHomotopyCategory ((truncation 2).map G)
  obtain ⟨s, ⟨hs⟩⟩ := hη.exists_compStruct e
  replace hs : homotopyHom η ≫ homotopyHom (s.map G) = homotopyHom e :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hs⟩
  obtain ⟨φ, hφ⟩ := hE y η
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (homotopyHom φ ≫ homotopyHom s)
  have h₁ : homotopyHom φ ≫ homotopyHom s = 𝟙 _ := hr.symm.trans (hU r
    ((congrArg (homotopyHom e ≫ H.map ·) hr).trans
      ((congrArg (homotopyHom e ≫ ·) (H.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.map (homotopyHom s)) hφ).trans hs)))))
  have h₂ : homotopyHom s ≫ homotopyHom φ = 𝟙 _ := (hη.bijective_homMk y).1
    ((congrArg (homotopyHom η ≫ ·) (H.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ H.map (homotopyHom φ)) hs).trans (hφ.trans ((Category.comp_id _).symm.trans
        (congrArg (homotopyHom η ≫ ·) (H.map_id (homotopyObj y)).symm))))))
  have : IsIso (homotopyHom s) := ⟨_, h₂, h₁⟩
  exact hη.of_homMk_eq s hs

end classes

variable {C S X : SSet.{u}}

namespace underObjects

section pair

variable (q : X ⟶ S) (G : X ⟶ C) (z : (S ⊗ C) _⦋0⦌)

/-- Objects under a pair of vertices are objects under the second one. -/
def pairSecond : underObjects (lift q G) z ⟶ underObjects G ((snd S C).app _ z) :=
  mk (base _ _) (homotopy (𝟙 _) ≫ snd S C)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd S C) (homotopy_ends _).1).trans
      (const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd S C) (homotopy_ends _).2).trans
      (by rw [Category.id_comp, Category.assoc, lift_snd])))

/-- Objects under a pair of vertices, as objects under the first one among those under the
second. -/
def ofPair : underObjects (lift q G) z ⟶
    underObjects (base G ((snd S C).app _ z) ≫ q) ((fst S C).app _ z) :=
  mk (pairSecond q G z) (homotopy (𝟙 _) ≫ fst S C)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst S C) (homotopy_ends _).1).trans
      (const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst S C) (homotopy_ends _).2).trans
      (by rw [Category.id_comp, Category.assoc, lift_fst, ← Category.assoc, pairSecond, mk_base])))

/-- Objects under a vertex among those under another one, as objects under the pair. -/
def toPair : underObjects (base G ((snd S C).app _ z) ≫ q) ((fst S C).app _ z) ⟶
    underObjects (lift q G) z :=
  mk (base _ _ ≫ base G _) (lift (homotopy (𝟙 _)) (homotopy (base _ _)))
    (by
      rw [comp_lift, (homotopy_ends _).1, (homotopy_ends _).1]
      rfl)
    (by
      rw [comp_lift, comp_lift, (homotopy_ends _).2, (homotopy_ends _).2, Category.id_comp,
        ← Category.assoc])

variable {q G z}

/-- The arrows out of the pair of vertices. -/
theorem homotopy_comp_toPair {Z : SSet.{u}}
    (f : Z ⟶ underObjects (base G ((snd S C).app _ z) ≫ q) ((fst S C).app _ z)) :
    homotopy (f ≫ toPair q G z) = lift (homotopy f) (homotopy (f ≫ base _ _)) := by
  rw [homotopy_comp, toPair, homotopy_mk, comp_lift, ← homotopy_comp, ← homotopy_comp,
    Category.comp_id]

/-- An object under the pair is one under the first vertex among those under the second. -/
theorem toPair_comp_ofPair : toPair q G z ≫ ofPair q G z = 𝟙 _ := by
  have h := homotopy_comp_toPair (𝟙 (underObjects (base G ((snd S C).app _ z) ≫ q)
    ((fst S C).app _ z)))
  rw [Category.id_comp, Category.id_comp] at h
  have h' : ∀ {Y : SSet.{u}} (p : S ⊗ C ⟶ Y), (toPair q G z ▷ Δ[1]) ≫ homotopy (𝟙 _) ≫ p =
      homotopy (toPair q G z) ≫ p := fun p => by
    rw [← Category.assoc, ← homotopy_comp, Category.comp_id]
  refine hom_ext ?_ ?_
  · rw [Category.assoc, ofPair, mk_base, Category.id_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, pairSecond, mk_base, toPair, mk_base]
    · rw [homotopy_comp, pairSecond, homotopy_mk, h', h, lift_snd]
  · rw [homotopy_comp, ofPair, homotopy_mk, h', h, lift_fst]

end pair

variable {q : X ⟶ S} {G : X ⟶ C} {z : (S ⊗ C) _⦋0⦌}

/-- If the pair of an identity and an arrow is universal for `(q, G)`, then the arrow is initial
over `q` among the arrows from its source to values of `G`. -/
theorem isInitialOver_ofEdge_of_pair [Quasicategory C] [Quasicategory X] [Quasicategory S]
    [InnerFibration q] {d : X _⦋0⦌} {e : Edge ((snd S C).app _ z) (G.app _ d)}
    {ε : Edge z ((lift q G).app _ d)} (h₁ : (fst S C).app _ ε.edge = S.σ 0 ((fst S C).app _ z))
    (h₂ : (snd S C).app _ ε.edge = e.edge) (h : IsUniversalArrow (lift q G) ε) :
    IsInitialOver (base G ((snd S C).app _ z) ≫ q) (ofEdge e) := by
  have := underObjects.quasicategory G ((snd S C).app _ z)
  have := (leftFibrations_base G ((snd S C).app _ z)).innerFibration
  have := quasicategory_tensorObj S C
  have : InnerFibration (base G ((snd S C).app _ z) ≫ q) :=
    ⟨MorphismProperty.comp_mem innerFibrations.{u} _ _
      (mem_innerFibrations (base G ((snd S C).app _ z))) (mem_innerFibrations _)⟩
  have hs : (fst S C).app _ z = (base G ((snd S C).app _ z) ≫ q).app _ (ofEdge e) := by
    refine Eq.trans ?_ (congrArg (q.app _) (base_ofEdge e)).symm
    exact ((δ_comp_σ_self_apply (i := (0 : Fin 1)) _).symm.trans
      (congrArg (S.δ 0) h₁.symm)).trans (congrArg Prod.fst ε.tgt_eq)
  let i : Edge ((fst S C).app _ z) ((base G ((snd S C).app _ z) ≫ q).app _ (ofEdge e)) :=
    (Edge.id _).ofEq rfl hs
  have hi : IsUniversalArrow (base G ((snd S C).app _ z) ≫ q) i := by
    refine isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
    have hbe : (toPair q G z).app _ (ofEdge i) = ofEdge ε := by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hom_ext ?_ ?_))
      · rw [Category.assoc, toPair, mk_base, ← Category.assoc, mk_base, mk_base, const_comp,
          base_ofEdge]
      · rw [homotopy_comp_toPair, mk_base, homotopy_mk, homotopy_mk, homotopy_const_ofEdge,
          ← comp_lift]
        refine congrArg (snd Δ[0] Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
        refine Eq.trans (Prod.ext ?_ ?_) (Equiv.apply_symm_apply SSet.yonedaEquiv ε.edge).symm
        · exact (Equiv.apply_symm_apply SSet.yonedaEquiv i.edge).trans h₁.symm
        · exact (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).trans h₂.symm
    obtain ⟨l, hl⟩ := isStronglyInitial_of_isUniversalArrow h n (σ ≫ toPair q G z)
      ((congrArg ((toPair q G z).app _) hσ).trans hbe)
    exact ⟨l ≫ ofPair q G z, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ofPair q G z) hl).trans ((Category.assoc _ _ _).trans
        ((congrArg (σ ≫ ·) toPair_comp_ofPair).trans (Category.comp_id σ))))⟩
  exact isInitialOver_of_isUniversalArrow _ (𝟙 S) i
    (hi.of_isos (Iso.refl _) (Iso.refl S) (Category.id_comp _) i rfl)
    ((RepresentableExamples.isUniversalArrow_iso (Iso.refl S) _).of_endpoints_eq rfl hs i rfl)

/-- An object under a vertex that is initial over a base is initial among those of its fibre. -/
theorem isStronglyInitial_fibre {s : S _⦋0⦌} {t : C _⦋0⦌} {d : (fibre q s : SSet.{u}) _⦋0⦌}
    (e : Edge t (G.app _ d.1)) (he : IsInitialOver (base G t ≫ q) (ofEdge e)) :
    IsStronglyInitial (ofEdge (G := (fibre q s).ι ≫ G) (d := d) e) := by
  intro n σ hσ
  let b : underObjects ((fibre q s).ι ≫ G) t ⟶ underObjects G t :=
    mk (base _ _ ≫ (fibre q s).ι) (homotopy (𝟙 _)) (homotopy_ends _).1
      ((homotopy_ends _).2.trans (by rw [Category.id_comp, Category.assoc]))
  have hb : ∀ {Z : SSet.{u}} (f : Z ⟶ underObjects ((fibre q s).ι ≫ G) t),
      homotopy (f ≫ b) = homotopy f := fun f => by
    rw [homotopy_comp, homotopy_mk, ← homotopy_comp, Category.comp_id]
  have hbb : b ≫ base G t = base _ _ ≫ (fibre q s).ι := mk_base _ _ _ _
  have hbe : b.app _ (ofEdge (G := (fibre q s).ι ≫ G) (d := d) e) = ofEdge e := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hom_ext ?_ ?_))
    · rw [Category.assoc, hbb, ← Category.assoc, mk_base, mk_base, const_comp]
      rfl
    · rw [hb, homotopy_mk, homotopy_mk]
      rfl
  obtain ⟨l, hl, hlq⟩ := he n (σ ≫ b) (SSet.const s)
    (by rw [Category.assoc, ← Category.assoc b, hbb, Category.assoc, fibre_ι_comp, comp_const,
      comp_const, comp_const])
    ((congrArg (b.app _) hσ).trans hbe)
  let g : Δ[n + 1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift (l ≫ base G t)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans hlq))
  have hg : g ≫ (fibre q s).ι = l ≫ base G t := Subcomplex.lift_ι _ _
  refine ⟨mk g (homotopy l) (homotopy_ends l).1
    ((homotopy_ends l).2.trans (by rw [← hg, Category.assoc])), hom_ext ?_ ?_⟩
  · refine (cancel_mono (fibre q s).ι).1 ?_
    rw [Category.assoc ∂Δ[n + 1].ι, mk_base, Category.assoc, hg, ← Category.assoc, hl,
      Category.assoc, hbb, Category.assoc]
  · rw [homotopy_comp, homotopy_mk, ← homotopy_comp, hl, hb]

end underObjects

/-- **Universal arrows in a fibre.**  If the pair of the identity of an object `s` and an arrow
`t ⟶ G d` with `d` over `s` is universal for `(q, G)`, then the arrow is universal for the
restriction of `G` to the fibre over `s`. -/
theorem IsUniversalArrow.fibre_of_pair [Quasicategory C] [Quasicategory X] [Quasicategory S]
    {q : X ⟶ S} [InnerFibration q] {G : X ⟶ C} {s : S _⦋0⦌} {t : C _⦋0⦌}
    [Quasicategory (fibre q s : SSet.{u})] {d : (fibre q s : SSet.{u}) _⦋0⦌}
    {e : Edge t (G.app _ d.1)} {ε : Edge (X := S ⊗ C) (s, t) ((lift q G).app _ d.1)}
    (hε : ε.edge = (S.σ 0 s, e.edge)) (h : IsUniversalArrow (lift q G) ε) :
    IsUniversalArrow ((fibre q s).ι ≫ G) (d := d) e := by
  have h' : IsInitialOver (underObjects.base G t ≫ q) (underObjects.ofEdge e) :=
    underObjects.isInitialOver_ofEdge_of_pair (z := ((s, t) : (S ⊗ C) _⦋0⦌)) (ε := ε)
      (congrArg Prod.fst hε) (congrArg Prod.snd hε) h
  exact underObjects.isUniversalArrow_of_isStronglyInitial
    (underObjects.isStronglyInitial_fibre e h')

end InfinityCat
