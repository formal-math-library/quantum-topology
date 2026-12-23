import Canon.Lemmas.InfinityCat.FreeSections.DiscreteCone
import Canon.Lemmas.InfinityCat.FreeSections.EmptyCone
import Canon.Lemmas.InfinityCat.FreeSections.PointStage
import Canon.Lemmas.InfinityCat.SectionKan.Extension
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Free sections on a value

Let `p : X ⟶ N(C)` be a coCartesian fibration whose fibres have colimit cones over `p` on the
arrows out of an object `c`.  For every section `x` there is a section that is free on the value
of `x` at `c`; its value at `d` is the sum of the arrows from the generator along the arrows
`c ⟶ d` (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.FreeSections.existsUnique_arrow_comp`: the values of a left Kan extension.
* `InfinityCat.FreeSections.exists_free`: free sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace InfinityCat.FreeSections

open SectionKan

variable {C : Type u} [Category.{0} C] (c : C)

/-- The objects of the part at time `0` over an object of the stage. -/
abbrev Under₀ (b : PointStage c) : Type u :=
  KanExtension.Below (Stage.IsBottom (fun b : C => b = c) (identities C)) b

/-- They have no arrows but identities. -/
theorem eq_of_under₀Hom {b : PointStage c} {k k' : Under₀ c b} (f : k ⟶ k') : k = k' := by
  obtain ⟨a, ⟨⟨⟩⟩, h⟩ := k
  obtain ⟨a', ⟨⟨⟩⟩, h'⟩ := k'
  obtain rfl : a = a' := (eq_bottomPoint c a).trans (eq_bottomPoint c a').symm
  obtain rfl : h = h' := by
    have w := CostructuredArrow.w f
    rw [show f.left = 𝟙 a from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
      Category.id_comp] at w
    exact w.symm
  rfl

instance thin_under₀ (b : PointStage c) : Quiver.IsThin (Under₀ c b) := fun _ _ =>
  ⟨fun _ _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩

/-- The arrow from time `0` at `c` to time `1` at `d` over `θ`. -/
def rise {d : C} (θ : c ⟶ d) :
    (bottomPoint c).obj ⟶ (Stage.top (fun b : C => b = c) (identities C)).obj d :=
  ⟨θ, Fin.zero_le _, fun h => absurd (show (1 : Fin 2) = 0 from h) (by decide)⟩

/-- The index of `θ`. -/
abbrev index {d : C} (θ : c ⟶ d) :
    Under₀ c ((Stage.top (fun b : C => b = c) (identities C)).obj d) :=
  CostructuredArrow.mk (S := (Stage.IsBottom (fun b : C => b = c) (identities C)).ι)
    (Y := bottomPoint c) (rise c θ)

/-- The arrow of `C` of an index. -/
def indexArrow {d : C} (k : Under₀ c ((Stage.top (fun b : C => b = c) (identities C)).obj d)) :
    c ⟶ d :=
  eqToHom (k.left.obj.mem k.left.property).symm ≫ k.hom.1

/-- Every index is that of its arrow. -/
theorem index_indexArrow {d : C}
    (k : Under₀ c ((Stage.top (fun b : C => b = c) (identities C)).obj d)) :
    index c (indexArrow c k) = k := by
  obtain ⟨a, ⟨⟨⟩⟩, h⟩ := k
  obtain rfl := eq_bottomPoint c a
  have : rise c (indexArrow c (CostructuredArrow.mk h)) = h :=
    Stage.hom_ext (Category.id_comp h.1)
  exact congrArg CostructuredArrow.mk this

variable {X : SSet.{u}} {p : X ⟶ nerve C} [InnerFibration p]
  (m : (pointSections c p : SSet.{u}) _⦋0⦌)
  (hcolim : ∀ b : PointStage c, ¬ Stage.IsBottom _ _ b → NerveCone.IsColimitOver p
    (nerveMap (KanExtension.cone (Stage.IsBottom _ _) (ComposableArrows.mk₀ b)) ≫
      (homVertexEquiv _ X).symm m.1))

omit [InnerFibration p] in
/-- The map of a vertex of the sections over the stage lies over the retraction. -/
theorem pointSections_comp : (homVertexEquiv _ X).symm m.1 ≫ p =
    nerveMap (Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C) :=
  sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ m)

omit [InnerFibration p] in
/-- The section at time `1`. -/
theorem homVertexEquiv_symm_endSection :
    (homVertexEquiv _ X).symm ((endSection c p).app _ m).1 =
      nerveMap (Stage.top (fun b : C => b = c) (identities C)) ≫
        (homVertexEquiv _ X).symm m.1 := by
  have h : endSection c p ≫ (sectionsIn p Set.univ).ι = (pointSections c p).ι ≫
      (MonoidalClosed.pre (nerveMap (Stage.top (fun b : C => b = c) (identities C)))).app X :=
    restrict_ι _ _ _
  have h₁ : ((endSection c p).app (op ⦋0⦌) m).1 =
      ((MonoidalClosed.pre (nerveMap (Stage.top (fun b : C => b = c) (identities C)))).app X).app
        (op ⦋0⦌) m.1 := congrArg (fun φ : (pointSections c p : SSet.{u}) ⟶
          (ihom (nerve C)).obj X => φ.app (op ⦋0⦌) m) h
  rw [h₁]
  exact homVertexEquiv_symm_pre_app _ _

include hcolim in
/-- **The values of the end of a left Kan extension are sums of the arrows from the generator.** -/
theorem existsUnique_arrow_comp
    (e : Edge ((bottomValue c p).app _ m) ((value p Set.univ c).app _ ((endSection c p).app _ m)))
    (he : e.edge.1 = ((homVertexEquiv _ X).symm m.1).app _
      (nerve.edgeMk ((Stage.toTop (fun b : C => b = c) (identities C)).app
        (bottomPoint c).obj)).edge)
    (d : C) (Y : ((truncation 2).obj
      (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory)
    (k : (c ⟶ d) → ((fibreι p c).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (fibre p (nerveEquiv.symm c) : SSet.{u}))
        ((bottomValue c p).app (op ⦋0⦌) m)) ⟶ (fibreι p d).obj Y))
    (hk : ∀ θ, (indexFunctor p).IsHomLift θ (k θ)) :
    ∃! b : (mapHo (value p Set.univ d)).obj (HomotopyCategory.mk
        ((endSection c p).app (op ⦋0⦌) m)) ⟶ Y,
      ∀ θ, (fibreι p c).map (HomotopyCategory.homMk e.toTruncated) ≫
        ((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk
          ((endSection c p).app (op ⦋0⦌) m)) ≫ (fibreι p d).map b = k θ := by
  obtain ⟨Y, rfl⟩ := HomotopyCategory.mk_surjective Y
  have := quasicategory_of_innerFibration p
  let b₁ := (Stage.top (fun b : C => b = c) (identities C)).obj d
  let t := (homVertexEquiv _ X).symm m.1
  let γ := KanExtension.cone (Stage.IsBottom (fun b : C => b = c) (identities C))
    (ComposableArrows.mk₀ b₁) ⋙ Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C
  let F := nerveMap (KanExtension.cone (Stage.IsBottom (fun b : C => b = c) (identities C))
    (ComposableArrows.mk₀ b₁)) ≫ t
  have hF : NerveCone.IsColimitOver p F :=
    hcolim b₁ fun h => absurd (show (1 : Fin 2) = 0 from h) (by decide)
  have hFp : F ≫ p = nerveMap γ := by
    rw [Category.assoc, pointSections_comp]
    rfl
  let L := (endSection c p).app (op ⦋0⦌) m
  have hsrc : ((bottomValue c p).app (op ⦋0⦌) m).1 =
      t.app (op ⦋0⦌) (nerveEquiv.symm (bottomPoint c).obj) :=
    fullSectionsValue_app_val _ _
  have htgt : ((value p Set.univ d).app (op ⦋0⦌) L).1 = t.app (op ⦋0⦌) (nerveEquiv.symm b₁) := by
    refine (fullSectionsValue_app_val (q := p) (u := 𝟙 (nerve C)) _ L).trans ?_
    rw [homVertexEquiv_symm_endSection]
    exact congrArg (t.app _) (ComposableArrows.ext₀ rfl)
  let ε : ∀ θ : c ⟶ d, Edge ((bottomValue c p).app (op ⦋0⦌) m).1
      ((value p Set.univ d).app (op ⦋0⦌) L).1 := fun θ =>
    Edge.mk (t.app (op ⦋1⦌) (nerve.edgeMk (rise c θ)).edge)
      (((nerve.edgeMk (rise c θ)).map t).src_eq.trans hsrc.symm)
      (((nerve.edgeMk (rise c θ)).map t).tgt_eq.trans htgt.symm)
  have hε : ∀ θ, HomotopyCategory.homMk (ε θ).toTruncated =
      (fibreι p c).map (HomotopyCategory.homMk e.toTruncated) ≫
        ((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk L) := fun θ => by
    let e₁ := e.map (fibre p (nerveEquiv.symm c)).ι
    let e₂ := MapEdge.component (valueHomotopy p Set.univ θ) (ι₀_valueHomotopy p Set.univ θ)
      (ι₁_valueHomotopy p Set.univ θ) L
    have h₁ : (fibreι p c).map (HomotopyCategory.homMk e.toTruncated) =
        HomotopyCategory.homMk e₁.toTruncated :=
      Truncated.mapHomotopyCategory_homMk ((truncation 2).map (fibre p (nerveEquiv.symm c)).ι)
        e.toTruncated
    have h₂ : ((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk L) =
        HomotopyCategory.homMk e₂.toTruncated := arrow_app p Set.univ θ L
    refine Eq.trans ?_ (congrArg₂ (fun u v => u ≫ v) h₁ h₂).symm
    let T : PointStage c := (Stage.top (fun b : C => b = c) (identities C)).obj c
    let α : (bottomPoint c).obj ⟶ T :=
      (Stage.toTop (fun b : C => b = c) (identities C)).app (bottomPoint c).obj
    let β : T ⟶ b₁ := (Stage.top (fun b : C => b = c) (identities C)).map θ
    have hαβ : α ≫ β = rise c θ := Stage.hom_ext (Category.id_comp θ)
    refine (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
      (t.app _ (ComposableArrows.mk₂ α β)) ?_ ?_ ?_).toTruncated).symm
    · exact ((δ_naturality_apply t 2 _).symm.trans
        (congrArg (t.app _) (nerve.δ₂_mk₂_eq α β))).trans he.symm
    · refine ((δ_naturality_apply t 0 _).symm.trans
        (congrArg (t.app _) (nerve.δ₀_mk₂_eq α β))).trans
          (Eq.trans ?_ (component_valueHomotopy p Set.univ θ L).symm)
      rw [homVertexEquiv_symm_endSection]
      exact congrArg (t.app _)
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · exact (δ_naturality_apply t 1 _).symm.trans (congrArg (t.app _)
        ((nerve.δ₁_mk₂_eq α β).trans (congrArg ComposableArrows.mk₁ hαβ)))
  have hb : F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))) =
      ((value p Set.univ d).app (op ⦋0⦌) L).1 :=
    (congrArg (t.app _) (ComposableArrows.ext₀ rfl)).trans htgt.symm
  rcases isEmpty_or_nonempty (c ⟶ d) with hcd | hcd
  · have : IsEmpty (KanExtension.Below (Stage.IsBottom (fun b : C => b = c) (identities C))
        ((ComposableArrows.mk₀ b₁).obj 0)) := ⟨fun i => hcd.false (indexArrow c i)⟩
    obtain ⟨hu⟩ := existsUnique_hom_of_isColimitOver (s := d) hF hb Y
    exact ⟨hu.default, fun θ => (hcd.false θ).elim, fun b' _ => hu.uniq b'⟩
  have : Nonempty (Under₀ c b₁) := hcd.map (index c)
  have ha : ∀ i : Under₀ c b₁, F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left i)) =
      ((bottomValue c p).app (op ⦋0⦌) m).1 := fun i => by
    rw [← index_indexArrow c i]
    exact (congrArg (t.app _) (ComposableArrows.ext₀ rfl)).trans hsrc.symm
  have hedge : ∀ θ : c ⟶ d,
      F.app _ (nerve.edgeMk (Join.edge (index c θ) (0 : Fin 1))).edge = (ε θ).edge := fun θ => by
    refine congrArg (t.app _) (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Stage.hom_ext (Category.comp_id θ)
  have hγ : ∀ θ : c ⟶ d, γ.map (Join.edge (index c θ) (0 : Fin 1)) = θ :=
    fun θ => Category.comp_id θ
  have hiso := isFibreModel_fibreι p d
  obtain ⟨r, ⟨hr, hrk⟩, hru⟩ := existsUnique_edge_comp (K := Under₀ c b₁)
    (fun {_ _} f => eq_of_under₀Hom c f) hF γ
    hFp hb ha (fun i => ε (indexArrow c i))
    (fun i => by
      conv_rhs => rw [← index_indexArrow c i]
      exact (hedge (indexArrow c i)).symm)
    (fun i => k (indexArrow c i))
    (fun i => by
      obtain ⟨θ, rfl⟩ : ∃ θ, i = index c θ := ⟨_, (index_indexArrow c i).symm⟩
      have hθ : indexArrow c (index c θ) = θ := Category.id_comp θ
      change (indexFunctor p).IsHomLift (γ.map _) (k (indexArrow c (index c θ)))
      rw [hθ]
      exact (hγ θ).symm ▸ hk θ)
  obtain ⟨b, hbr⟩ := hiso.exists_map_eq
    (x := HomotopyCategory.mk ((value p Set.univ d).app (op ⦋0⦌) L))
    (y := HomotopyCategory.mk Y) r hr
  have hθ : ∀ θ : c ⟶ d, indexArrow c (index c θ) = θ := fun θ => Category.id_comp θ
  refine ⟨b, fun θ => ?_, fun b' hb' => hiso.map_injective (Eq.trans ?_ hbr.symm)⟩
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg₂ (fun u v => u ≫ v) (hε θ).symm hbr)).trans ?_
    have h := hrk (index c θ)
    rwa [hθ] at h
  · refine hru _ ⟨hiso.isHomLift b', fun i => ?_⟩
    exact ((congrArg (fun u => u ≫ (fibreι p d).map b') (hε (indexArrow c i))).trans
      (Category.assoc _ _ _)).trans (hb' _)

omit m hcolim in
/-- **Free sections exist.**  A section free on the value of `x` at `c`, whose values are the sums
of the arrows from the generator. -/
theorem exists_free (hp : IsCoCartesianFibration p)
    (hcol : ∀ b : PointStage c, ¬ Stage.IsBottom _ _ b → ∀ d₁ : nerve (Under₀ c b) ⟶ X,
      d₁ ≫ p = SSet.const (nerveEquiv.symm b.obj) →
        ∃ F₁ : nerve (Join (Under₀ c b) (Fin 1)) ⟶ X,
          F₁ ≫ p = SSet.const (nerveEquiv.symm b.obj) ∧
            nerveMap (Join.inclLeft _ _) ≫ F₁ = d₁ ∧ NerveCone.IsColimitOver p F₁)
    (x : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌) :
    ∃ (L : ((truncation 2).obj (sectionsIn p Set.univ : SSet.{u})).HomotopyCategory)
      (η : (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x) ⟶
        (mapHo (value p Set.univ c)).obj L),
      (∀ M, Function.Bijective fun g : L ⟶ M => η ≫ (mapHo (value p Set.univ c)).map g) ∧
      ∀ (d : C) (Y : ((truncation 2).obj
          (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory)
        (k : (c ⟶ d) → ((fibreι p c).obj
          ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x)) ⟶ (fibreι p d).obj Y)),
        (∀ θ, (indexFunctor p).IsHomLift θ (k θ)) →
          ∃! b : (mapHo (value p Set.univ d)).obj L ⟶ Y, ∀ θ,
            (fibreι p c).map η ≫ ((valueArrows p Set.univ).arrow θ).app L ≫
              (fibreι p d).map b = k θ := by
  let x' := (homVertexEquiv _ X).symm x.1
  have hx' : x' ≫ p = 𝟙 (nerve C) :=
    sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ x)
  let s : nerve (PointBottom c) ⟶ X := nerveMap
    (Stage.bottom (fun b : C => b = c) (identities C) ⋙
      Stage.proj (fun b : C => b = c) (identities C)) ≫ x'
  let u₀ := nerveMap (Stage.bottom (fun b : C => b = c) (identities C) ⋙
    Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C)
  have hs : s ≫ p = u₀ := by
    rw [Category.assoc, hx', Category.comp_id]
    rfl
  -- the sections at time `1` of left Kan extensions of `s`
  let P₁ : Set (((ihom (nerve C)).obj X) _⦋0⦌) := {v | ∃ t : nerve (PointStage c) ⟶ X,
    t ≫ p = nerveMap (Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C) ∧
    (∀ b, ¬ Stage.IsBottom _ _ b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom _ _) (ComposableArrows.mk₀ b)) ≫ t)) ∧
    nerveMap (Stage.bottom (fun b : C => b = c) (identities C)) ≫ t = s ∧
    v = homVertexEquiv _ X (nerveMap (Stage.top (fun b : C => b = c) (identities C)) ≫ t)}
  obtain ⟨g₀, hg₀⟩ := exists_hom_sectionsWith (P := fun f => homVertexEquiv _ X f ∈
      ({homVertexEquiv _ X s} : Set _)) (π := p) (m := u₀) (S := Δ[0]) (fst _ _ ≫ s)
    (by rw [Category.assoc, hs]) fun v => by
      rw [lift_fst_assoc, Category.id_comp]
      exact rfl
  let a₀ : (fullSections p u₀ {homVertexEquiv _ X s} : SSet.{u}) _⦋0⦌ :=
    ⟨(g₀.app _ (stdSimplex.obj₀Equiv.symm 0)).1, (g₀.app _ _).2.1,
      (vertex_mem_fullSubcomplex_iff _).2 (by
        have h := (vertex_mem_fullSubcomplex_iff _).1
          (g₀.app _ (stdSimplex.obj₀Equiv.symm 0)).2.2
        simpa using h)⟩
  obtain ⟨m₁, -, -⟩ := exists_isInitialOver_restrictBottom (O := fun b : C => b = c)
    (W := identities C) (p := p) (G := 𝟭 C) (P₀ := {homVertexEquiv _ X s}) (P₁ := P₁)
    (fun s' hs'p hs' b hb => by
      obtain rfl : s' = s := (homVertexEquiv _ X).injective hs'
      obtain ⟨F, hFl, hFp, hFc⟩ := NerveCone.exists_isColimitOver hp
        (KanExtension.cone (Stage.IsBottom _ _) (ComposableArrows.mk₀ b) ⋙
          Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C)
        (nerveMap (CostructuredArrow.proj _ b) ≫ s)
        (by rw [Category.assoc, hs]; rfl) (hcol b hb)
      exact ⟨F, hFp, hFc, hFl⟩)
    (fun t htp htb htc => ⟨t, htp, htc, (homVertexEquiv _ X).injective htb, rfl⟩) a₀
  obtain ⟨t, htp, htc, htb, -⟩ := ((vertex_mem_fullSubcomplex_iff _).1 m₁.2.2).2
  obtain ⟨g₁, hg₁⟩ := exists_hom_sectionsWith (P := fun f => homVertexEquiv _ X f ∈
      stageCondition (O := fun b : C => b = c) (W := identities C) (Set.univ : Set _) Set.univ)
    (π := p) (m := nerveMap (Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C)) (S := Δ[0])
    (fst _ _ ≫ t) (by rw [Category.assoc, htp]) fun _ => ⟨trivial, trivial⟩
  let m : (pointSections c p : SSet.{u}) _⦋0⦌ := ⟨(g₁.app _ (stdSimplex.obj₀Equiv.symm 0)).1,
    (g₁.app _ _).2.1, (vertex_mem_fullSubcomplex_iff _).2 ⟨trivial, trivial⟩⟩
  have hm : (homVertexEquiv _ X).symm m.1 = t := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (g₁ ≫ Subcomplex.ι _) _).trans ?_
    rw [hg₁, lift_fst_assoc, Category.id_comp]
  have hcolim : ∀ b : PointStage c, ¬ Stage.IsBottom _ _ b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom _ _) (ComposableArrows.mk₀ b)) ≫
        (homVertexEquiv _ X).symm m.1) := by
    rw [hm]
    exact htc
  have hval : (bottomValue c p).app (op ⦋0⦌) m = (value p Set.univ c).app (op ⦋0⦌) x := by
    refine Subtype.ext ((fullSectionsValue_app_val _ _).trans
      (Eq.trans ?_ (fullSectionsValue_app_val (q := p) (u := 𝟙 (nerve C)) _ x).symm))
    rw [hm]
    exact ((congrArg (t.app _) (ComposableArrows.ext₀ rfl)).trans
      (congrArg (fun φ : nerve (PointBottom c) ⟶ X =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (bottomPoint c))) htb)).trans
          (congrArg (x'.app _) (ComposableArrows.ext₀ rfl))
  obtain ⟨e, he, hbij⟩ := exists_edge_bijective c p m hcolim
  refine ⟨HomotopyCategory.mk ((endSection c p).app _ m), ?_⟩
  have key : ∀ a : (fibre p (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌,
      (bottomValue c p).app (op ⦋0⦌) m = a →
      ∃ η : HomotopyCategory.mk (V := (truncation 2).obj
          (fibre p (nerveEquiv.symm c) : SSet.{u})) a ⟶
          (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk ((endSection c p).app _ m)),
        (∀ M, Function.Bijective fun g : _ ⟶ M => η ≫ (mapHo (value p Set.univ c)).map g) ∧
        ∀ (d : C) (Y : ((truncation 2).obj
            (fibre p (nerveEquiv.symm d) : SSet.{u})).HomotopyCategory)
          (k : (c ⟶ d) → ((fibreι p c).obj (HomotopyCategory.mk a) ⟶ (fibreι p d).obj Y)),
          (∀ θ, (indexFunctor p).IsHomLift θ (k θ)) →
            ∃! b : (mapHo (value p Set.univ d)).obj
                (HomotopyCategory.mk ((endSection c p).app _ m)) ⟶ Y, ∀ θ,
              (fibreι p c).map η ≫ ((valueArrows p Set.univ).arrow θ).app _ ≫
                (fibreι p d).map b = k θ := by
    rintro a rfl
    refine ⟨HomotopyCategory.homMk e.toTruncated, fun M => ?_,
      existsUnique_arrow_comp c m hcolim e he⟩
    obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
    exact hbij M
  exact key _ hval

end InfinityCat.FreeSections
