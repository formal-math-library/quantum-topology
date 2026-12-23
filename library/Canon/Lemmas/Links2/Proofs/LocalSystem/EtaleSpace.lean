import Canon.Lemmas.Links2.LocalSystem.EtaleCovering
import Canon.Lemmas.Links2.LocalSystem.Transport
import Canon.Lemmas.Links2.Proofs.LocalSystem.Extension
import Canon.Published2.LocalSystem.HomSheaf

/-!
# The étalé space of the morphisms to a local system

Let a local system with values in a category be given by a diagram `L` of isomorphisms on a directed
basis `B` of open sets, and let `c` be an object of the category. The space of the morphisms from
`c` to the stalks of `L`, with the finest topology for which the morphisms to the values of `L` give
continuous sections, is the étalé space of the sheaf of morphisms from `c` to the local system.

## Main results

* `Published2.Links.LocalSystem.etaleHomeomorph`: the homeomorphism, over `X`.
* `Published2.Links.LocalSystem.etaleEquiv_etaleSection`: it respects the sections.
* `Published2.Links.LocalSystem.transport_germEquiv`: it respects parallel transport.
-/

open CategoryTheory TopologicalSpace Opposite Canon TopCat TopCat.Presheaf Function
open Published2.LocalSystem.Cover

noncomputable section

namespace Published2.Links.LocalSystem

universe u v w

variable {X : TopCat.{v}} {J' : Type w} [Category* J'] {C : Type u} [Category.{v} C]

section Sheaf

variable (U : J' ⥤ Opens X) (L : J'ᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : J'ᵒᵖ} (f : i ⟶ j), IsIso (L.map f)] (c : C)

/-- The section of the sheaf `Hom(c, L)` over a member of the cover given by a morphism from `c` to
the value of `L` there. -/
def memberSection (i : J') (f : c ⟶ L.obj (op i)) :
    (Published2.LocalSystem.homSheaf U L c).presheaf.obj (op (U.obj i)) :=
  ⟨fun x => f ≫ toStalk U L i x x.2, PrelocalPredicate.sheafifyOf ⟨i, f, le_rfl, fun _ => rfl⟩⟩

/-- The morphism to the stalk given by a germ of the sheaf `Hom(c, L)`. -/
def germValue (x : X) :
    (Published2.LocalSystem.homSheaf U L c).presheaf.stalk x → (c ⟶ stalk U L x) :=
  stalkToFiber _ x

/-- The morphism given by the germ of a section is the value of the section. -/
theorem germValue_germ (V : Opens X)
    (s : (Published2.LocalSystem.homSheaf U L c).presheaf.obj (op V)) (x : X) (hx : x ∈ V) :
    germValue U L c x ((Published2.LocalSystem.homSheaf U L c).presheaf.germ V x hx s) =
      s.1 ⟨x, hx⟩ :=
  stalkToFiber_germ _ _ _ _ _

/-- Every germ of the sheaf `Hom(c, L)` at a point of a member of the cover is the germ of one
morphism from `c` to the value of `L` there. -/
theorem germ_memberSection (i : J') (x : X) (hx : x ∈ U.obj i)
    (g : (Published2.LocalSystem.homSheaf U L c).presheaf.stalk x) :
    (Published2.LocalSystem.homSheaf U L c).presheaf.germ (U.obj i) x hx
      (memberSection U L c i (germValue U L c x g ≫ inv (toStalk U L i x hx))) = g := by
  obtain ⟨V, hV, s, rfl⟩ := (Published2.LocalSystem.homSheaf U L c).presheaf.exists_germ_eq g
  rw [germValue_germ]
  obtain ⟨V', hV', a, i', f, hi', hf⟩ := s.2 ⟨x, hV⟩
  obtain ⟨k, p, q, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (⟨i, hx⟩ : Around U x) ⟨i', hi' hV'⟩
  refine TopCat.Presheaf.germ_ext _ (V' ⊓ U.obj k.1) ⟨hV', k.2⟩
    (homOfLE (inf_le_right.trans (U.map p.hom).le)) (homOfLE (inf_le_left.trans a.le))
    (Subtype.ext (funext fun y => ?_))
  have hs : ∀ y : V', s.1 ⟨y, a.le y.2⟩ = f ≫ toStalk U L i' y (hi' y.2) := hf
  have hx' : s.1 ⟨x, hV⟩ ≫ inv (toStalk U L i x hx) ≫ L.map p.hom.op = f ≫ L.map q.hom.op := by
    rw [hs ⟨x, hV'⟩, ← cancel_mono (toStalk U L k.1 x k.2)]
    simp only [Category.assoc, map_toStalk, IsIso.inv_hom_id, Category.comp_id]
  change (s.1 ⟨x, hV⟩ ≫ inv (toStalk U L i x hx)) ≫ toStalk U L i y.1 ((U.map p.hom).le y.2.2) =
    s.1 ⟨y.1, a.le y.2.1⟩
  rw [hs ⟨y.1, y.2.1⟩, ← map_toStalk U L p.hom y.1 y.2.2, ← map_toStalk U L q.hom y.1 y.2.2,
    ← Category.assoc f, ← hx', Category.assoc, Category.assoc, Category.assoc]

/-- The germs of the sheaf `Hom(c, L)` at a point are the morphisms from `c` to the stalk of `L`. -/
def germEquiv (x : X) :
    (Published2.LocalSystem.homSheaf U L c).presheaf.stalk x ≃ (c ⟶ stalk U L x) :=
  .ofBijective (germValue U L c x) (by
    obtain ⟨i, hi⟩ := (IsCofiltered.nonempty (C := Around U x)).some
    refine ⟨fun g g' h => ?_, fun f => ⟨_, (germValue_germ U L c _ (memberSection U L c i
      (f ≫ inv (toStalk U L i x hi))) x hi).trans ?_⟩⟩
    · rw [← germ_memberSection U L c i x hi g, h, germ_memberSection]
    · exact (Category.assoc _ _ _).trans (by simp))

/-- The germ of the section given by a morphism to the value of `L` on a member of the cover. -/
theorem germEquiv_memberSection (i : J') (f : c ⟶ L.obj (op i)) (x : X) (hx : x ∈ U.obj i) :
    germEquiv U L c x ((Published2.LocalSystem.homSheaf U L c).presheaf.germ _ x hx
      (memberSection U L c i f)) = f ≫ toStalk U L i x hx :=
  germValue_germ U L c _ _ x hx

end Sheaf

section Etale

variable {J : Type*} [Preorder J] {B : J → Opens X} (L : J ⥤ C)
  [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)] {φ : J' ⥤ J} {U : J' ⥤ Opens X}
  [∀ x : X, IsCofiltered (Around U x)] (h : IsRefinement φ U B) (hB : IsDownDirectedCover B) (c : C)

/-- The points of the two étalé spaces, over the same point of `X`. -/
def etaleEquiv : LocalSystemExtension.EtaleSpace L hB c ≃
    (Published2.LocalSystem.homSheaf U (restrictions L φ) c).presheaf.EtaleSpace where
  toFun e := ⟨e.1, (germEquiv U (restrictions L φ) c e.1).symm
    (e.2 ≫ (stalkCompare L h hB e.1).hom)⟩
  invFun g := ⟨g.base, germEquiv U (restrictions L φ) c g.base g.germ ≫
    (stalkCompare L h hB g.base).inv⟩
  left_inv e := Sigma.ext rfl (heq_of_eq (by simp))
  right_inv g := by simp

/-- A morphism to the value of the diagram gives the same section in both étalé spaces. -/
theorem etaleEquiv_etaleSection (i : J') (f : c ⟶ L.obj (φ.obj i)) (x : U.obj i) :
    etaleEquiv L h hB c (LocalSystemExtension.etaleSection L hB c (φ.obj i) f ⟨x, h.le i x.2⟩) =
      Published2.LocalSystem.etaleSection (memberSection U (restrictions L φ) c i f) x := by
  refine congrArg (EtaleSpace.mk x.1) ((Equiv.symm_apply_eq _).2 ?_)
  refine ((Category.assoc _ _ _).trans (congrArg (f ≫ ·)
    (stalkIso_stalkCompare L h hB i x.1 x.2))).trans ?_
  exact (germEquiv_memberSection U (restrictions L φ) c i f x.1 x.2).symm

/-- **The étalé spaces.**  The space of the morphisms from `c` to the stalks of the diagram is the
étalé space of the sheaf of morphisms from `c` to the local system. -/
def etaleHomeomorph : LocalSystemExtension.EtaleSpace L hB c ≃ₜ
    (Published2.LocalSystem.homSheaf U (restrictions L φ) c).presheaf.EtaleSpace where
  toEquiv := etaleEquiv L h hB c
  continuous_toFun := by
    refine continuous_def.2 fun W hW => (LocalSystemExtension.isOpen_iff L hB c).2 fun j f => ?_
    obtain ⟨i, hij, hi⟩ := h.exists_le j
    let f' : c ⟶ L.obj (φ.obj i) := f ≫ inv (L.map (homOfLE hij))
    have key : ∀ x : B j, etaleEquiv L h hB c (LocalSystemExtension.etaleSection L hB c j f x) =
        Published2.LocalSystem.etaleSection (memberSection U (restrictions L φ) c i f')
          ⟨x, hi x.2⟩ := fun x => by
      rw [← etaleEquiv_etaleSection L h hB c i f' ⟨x, hi x.2⟩]
      refine congrArg _ (Sigma.ext rfl (heq_of_eq ?_))
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (f ≫ ·) (LocalSystemExtension.stalkIso_hom_eq L hB hij (h.le i (hi x.2)) x.2)
    have e : LocalSystemExtension.etaleSection L hB c j f ⁻¹' (etaleEquiv L h hB c ⁻¹' W) =
        (Published2.LocalSystem.etaleSection (memberSection U (restrictions L φ) c i f') ∘
          Set.inclusion hi) ⁻¹' W := Set.ext fun x => iff_of_eq (congrArg (· ∈ W) (key x))
    exact e ▸ hW.preimage ((ContinuousMap.continuous _).comp (continuous_inclusion hi))
  continuous_invFun := by
    refine continuous_def.2 fun W hW => Published2.LocalSystem.isOpen_etaleSpace_iff.2 fun V s => ?_
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨V', hV', a, i, f, hi, hf⟩ := s.2 x
    have key : ∀ y (hy : y ∈ V'), (etaleEquiv L h hB c).symm
        (Published2.LocalSystem.etaleSection s ⟨y, a.le hy⟩) =
          LocalSystemExtension.etaleSection L hB c (φ.obj i) f ⟨y, h.le i (hi hy)⟩ := fun y hy => by
      rw [Equiv.symm_apply_eq, etaleEquiv_etaleSection L h hB c i f ⟨y, hi hy⟩]
      refine congrArg (EtaleSpace.mk y) ((germEquiv U (restrictions L φ) c y).injective ?_)
      rw [germEquiv_memberSection]
      exact (germValue_germ U (restrictions L φ) c V s y (a.le hy)).trans (hf ⟨y, hy⟩)
    have hO : IsOpen {y : V' | LocalSystemExtension.etaleSection L hB c (φ.obj i) f
        ⟨y, h.le i (hi y.2)⟩ ∈ W} :=
      hW.preimage ((LocalSystemExtension.continuous_etaleSection L hB c (φ.obj i) f).comp
        (continuous_inclusion (hi.trans (h.le i))))
    filter_upwards [((V'.isOpen.isOpenMap_subtype_val _ hO).preimage
      continuous_subtype_val).mem_nhds ⟨⟨x, hV'⟩, (congrArg (· ∈ W) (key x hV')).mp hx, rfl⟩]
    rintro y ⟨z, hz, hzy⟩
    obtain ⟨z, hzV⟩ := z
    obtain rfl : z = y.1 := hzy
    exact (congrArg (· ∈ W) (key y.1 hzV)).mpr hz

/-- **The projections.**  The homeomorphism of the étalé spaces lies over `X`. -/
theorem base_etaleHomeomorph (e : LocalSystemExtension.EtaleSpace L hB c) :
    (etaleHomeomorph L h hB c e).base = LocalSystemExtension.proj L hB c e := rfl

include h hB in
/-- The étalé space of the sheaf of morphisms from `c` to the local system is a covering space. -/
theorem isCoveringMap_base_homSheaf : IsCoveringMap (EtaleSpace.base
    (F := (Published2.LocalSystem.homSheaf U (restrictions L φ) c).presheaf)) :=
  ((LocalSystemExtension.isCoveringMap_proj L hB c).comp_homeomorph
    (etaleHomeomorph L h hB c).symm :)

/-- **Parallel transport.**  The transport of the morphisms from `c` to the stalks of the diagram is
the parallel transport of the germs in the sheaf of morphisms from `c` to the local system. -/
theorem transport_germEquiv
    (hF : IsCoveringMap (EtaleSpace.base
      (F := (Published2.LocalSystem.homSheaf U (restrictions L φ) c).presheaf)))
    {x y : X} (γ : Path.Homotopic.Quotient x y) (f : c ⟶ LocalSystemExtension.stalk L hB x) :
    LocalSystemExtension.transport L hB c γ f ≫ (stalkCompare L h hB y).hom =
      germEquiv U (restrictions L φ) c y (Published2.LocalSystem.transport hF γ
        ((germEquiv U (restrictions L φ) c x).symm (f ≫ (stalkCompare L h hB x).hom))) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  have hp := LocalSystemExtension.isCoveringMap_proj L hB c
  let Γ := hp.liftPath p (⟨x, f⟩ : LocalSystemExtension.EtaleSpace L hB c) p.source
  have h₁ : Γ 1 = ⟨y, LocalSystemExtension.transport L hB c (.mk p) f⟩ :=
    congrArg Subtype.val (LocalSystemExtension.fiberMk_val L hB c (hp.monodromy (.mk p)
      (LocalSystemExtension.fiberMk L hB c f))).symm
  let Γ' : C(unitInterval, _) := ⟨fun t => etaleHomeomorph L h hB c (Γ t),
    (etaleHomeomorph L h hB c).continuous.comp Γ.continuous⟩
  exact (Equiv.symm_apply_eq _).1 (Published2.LocalSystem.transport_eq_of_lift hF p Γ'
    (fun t => congrFun (hp.liftPath_lifts (p : C(unitInterval, X)) ⟨x, f⟩ p.source) t) _
    (congrArg (etaleHomeomorph L h hB c) (hp.liftPath_zero (p : C(unitInterval, X)) _ _)) _
    (congrArg (etaleHomeomorph L h hB c) h₁)).symm

end Etale

end Published2.Links.LocalSystem
