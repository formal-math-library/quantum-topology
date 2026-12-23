import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone

/-!
# The regular module is a unit object

Over a step that starts at the empty pointed set the objects at the start over a labelled map
have a last one: the null map with the same target and labels.  Its arrow to the map lies over
an identity and is invertible, by comparison with the null maps of the two positions.  So the
algebra evaluated at the targets is a transport, and its edge from the module at the empty set
to the regular module is coCartesian (Lurie, *Higher algebra*, Theorem 4.5.2.1).

## Main results

* `InfinityCat.LabelledSemiInert.isTransport_algebraSection`
* `InfinityCat.commutativeModulesOver.isUnitObject_regularModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The classes of the images of composable arrows under a map on a nerve compose. -/
theorem homMk_map_edgeMk_comp {L : Type u} [Category.{0} L] (F : nerve L ⟶ C) {a b c : L}
    (f : a ⟶ b) (g : b ⟶ c) :
    Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ((nerve.edgeMk g).map F).toTruncated =
      Truncated.HomotopyCategory.homMk ((nerve.edgeMk (f ≫ g)).map F).toTruncated :=
  Truncated.HomotopyCategory.homMk_comp_homMk
    ((((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map F).toTruncated)

namespace LabelledSemiInert

/-- **The algebra at the targets is a transport** over a step out of the empty pointed set. -/
theorem isTransport_algebraSection [InnerFibration q]
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) {σ : ComposableArrows FinPtd.{u} 1}
    (h0 : IsEmpty (Fin (σ.obj 0).card)) :
    IsTransport q (SemiInertOver.target σ ≫ algebraSection q A) := by
  let q₀ : C ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q₀ := ‹InnerFibration q›
  have : Quasicategory C := quasicategory_of_innerFibration q₀
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  intro F hF hG b hb
  simp only [IsInitialPart, not_or] at hb
  have hlev : SemiInertOver.lev b.base = 1 :=
    (Fin.eq_one_of_ne_zero _ hb.1 :)
  let T := b.base.obj.right
  let null (i : Fin 2) : SemiInertOver σ :=
    ⟨{ left := i, right := T, hom := fun _ => none }, fun _ _ _ h => absurd rfl h⟩
  let o : LabelledSemiInert σ := (ofSemiInert σ).obj (null 0)
  let t : LabelledSemiInert σ := ⟨null 0, b.label, fun _ => Fin.zero_le _, fun _ _ h => nomatch h⟩
  let n₁ : LabelledSemiInert σ := (ofSemiInert σ).obj (null 1)
  have hpure : IsPure b := fun z =>
    (le_antisymm (Fin.le_last _) (hlev ▸ b.lev_le_label z : (1 : Fin 2) ≤ b.label z)).trans
      hlev.symm
  have hlabel : ∀ z, b.label z = 1 := fun z => (hpure z).trans hlev
  let u₁ : null 0 ⟶ null 1 := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _), right := 𝟙 T, w := funext fun i => h0.elim i }
  let u₂ : null 0 ⟶ b.base := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _), right := 𝟙 T, w := funext fun i => h0.elim i }
  let ot : o ⟶ t := ⟨𝟙 (null 0), fun z z' e => Fin.zero_le _⟩
  let tn : t ⟶ n₁ := ⟨u₁, fun z z' e => (hlabel z).le⟩
  let tb : t ⟶ b := ⟨u₂, fun z z' e => by
    obtain rfl : z = z' := Option.some.inj e
    exact le_rfl⟩
  -- values at pure maps are values of the algebra
  have hmk : ∀ {x y : SemiInertOver σ} (g : x ⟶ y),
      F.app _ (nerve.edgeMk ((ofSemiInert σ).map g)).edge =
        (algebraSection q A).app _ ((SemiInertOver.target σ).app _ (nerve.edgeMk g).edge) :=
    fun g => by
      have e : (nerveMap (ofSemiInert σ)).app _ (nerve.edgeMk g).edge =
          (nerve.edgeMk ((ofSemiInert σ).map g)).edge :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (congrArg (F.app _) e).symm.trans
        (congrArg (fun ψ : nerve (SemiInertOver σ) ⟶ C => ψ.app _ (nerve.edgeMk g).edge) hG)
  have hdeg : ∀ {x y : SemiInertOver σ} (g : x ⟶ y) (hxy : x.obj.right = y.obj.right),
      g.hom.right = eqToHom hxy →
        C.IsInvertibleEdge (F.app _ (nerve.edgeMk ((ofSemiInert σ).map g)).edge) := by
    intro x y g hxy hg
    rw [hmk g, show (SemiInertOver.target σ).app _ (nerve.edgeMk g).edge =
      NFin.{u}.σ 0 (ComposableArrows.mk₀ x.obj.right) from
        ComposableArrows.ext₁ rfl hxy.symm (by simp; exact hg)]
    exact ⟨((Edge.InvStruct.invStructId (X := NFin.{u}) (ComposableArrows.mk₀ x.obj.right)).map
      (algebraSection q A)).ofEq rfl⟩
  have hinert : ∀ {x y : LabelledSemiInert σ} (f : x ⟶ y), IsInertHom f →
      ∀ s : NFin.{u} _⦋0⦌, (target σ).app _ (nerve.edgeMk f).edge = NFin.{u}.σ 0 s →
        C.IsInvertibleEdge (F.app _ (nerve.edgeMk f).edge) := fun f hf s hs => by
    obtain ⟨I⟩ := (hF.2 _ _ f hf).invStruct_of_degenerate (s := s)
      ((congrArg (fun ψ => ψ.app _ (nerve.edgeMk f).edge) hF.1).trans hs)
    exact ⟨I.ofEq rfl⟩
  have htn : C.IsInvertibleEdge (F.app _ (nerve.edgeMk tn).edge) :=
    hinert tn ⟨fun z => ⟨z, rfl, fun y hy => Option.some.inj hy⟩,
      fun z z' e => (hlabel z).trans rfl, Or.inr fun _ => rfl⟩ (ComposableArrows.mk₀ T)
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hon : C.IsInvertibleEdge (F.app _ (nerve.edgeMk (ot ≫ tn)).edge) := by
    have e : ot ≫ tn = (ofSemiInert σ).map u₁ := hom_ext (Category.id_comp _)
    rw [e]
    exact hdeg u₁ rfl rfl
  have hob : C.IsInvertibleEdge (F.app _ (nerve.edgeMk (ot ≫ tb)).edge) := by
    obtain ⟨x, l, h₁, h₂⟩ := b
    obtain rfl : l = fun _ => SemiInertOver.lev x := funext hpure
    have e : ot ≫ tb = (ofSemiInert σ).map u₂ := hom_ext (Category.id_comp _)
    exact e ▸ hdeg u₂ rfl rfl
  -- two out of three
  have hcls : ∀ {x y : LabelledSemiInert σ} (f : x ⟶ y),
      C.IsInvertibleEdge (F.app _ (nerve.edgeMk f).edge) ↔
        IsIso (Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map F).toTruncated) :=
    fun f => isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk f).map F)
  have htb : C.IsInvertibleEdge (F.app _ (nerve.edgeMk tb).edge) := by
    rw [hcls] at htn hon hob ⊢
    replace hon := (congrArg (fun φ => IsIso φ) (homMk_map_edgeMk_comp F ot tn)).mpr hon
    replace hob := (congrArg (fun φ => IsIso φ) (homMk_map_edgeMk_comp F ot tb)).mpr hob
    have := IsIso.of_isIso_comp_right
      (Truncated.HomotopyCategory.homMk ((nerve.edgeMk ot).map F).toTruncated)
      (Truncated.HomotopyCategory.homMk ((nerve.edgeMk tn).map F).toTruncated)
    exact IsIso.of_isIso_comp_left
      (Truncated.HomotopyCategory.homMk ((nerve.edgeMk ot).map F).toTruncated) _
  -- the last object at the start
  let K := KanExtension.Below (IsInitialPart (σ := σ)) b
  let t' : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) := ⟨t, Or.inl rfl⟩
  let tK : K := CostructuredArrow.mk (S := ObjectProperty.ι _) (Y := t') tb
  have hterm : IsTerminal tK := by
    have hzero : ∀ a : K, SemiInertOver.lev a.left.obj.base = 0 := fun a => by
      rcases a.left.property with h | h
      · exact h
      · by_contra hne
        refine hb.2 fun j => ?_
        have hl : SemiInertOver.lev a.left.obj.base = SemiInertOver.lev b.base :=
          (Fin.eq_one_of_ne_zero _ hne).trans hlev.symm
        have key : ∀ {i i' : Fin 2} (φ : i ⟶ i'), i = i' →
            ∀ y : Fin (σ.obj i').card, ∃ x, σ.map φ x = some y := by
          rintro i _ φ rfl y
          refine ⟨y, ?_⟩
          rw [Subsingleton.elim φ (𝟙 i), σ.map_id]
          rfl
        obtain ⟨i, hi⟩ := key a.hom.toHom.hom.left hl j
        have hw : (σ.map a.hom.toHom.hom.left i).bind b.base.obj.hom =
            (a.left.obj.base.obj.hom i).bind a.hom.toHom.hom.right :=
          congrFun a.hom.toHom.hom.w i
        rw [hi, h i] at hw
        exact hw
    refine IsTerminal.ofUniqueHom (fun a => CostructuredArrow.homMk
      (ObjectProperty.homMk ⟨ObjectProperty.homMk
        { left := homOfLE (hzero a).le
          right := a.hom.toHom.hom.right
          w := funext fun i => (Fin.cast (congrArg (fun j => (σ.obj j).card) (hzero a)) i |>
            h0.elim) }, a.hom.label_le⟩) ?_) fun a m => ?_
    · refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_))
      exact Category.comp_id a.hom.toHom.hom.right
    · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
        (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_))))
      exact (Category.comp_id _).symm.trans
        (congrArg (fun f => f.toHom.hom.right) (CostructuredArrow.w m))
  refine NerveCone.isColimitOver_of_isTerminal hterm ?_
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr
    (isCoCartesianEdge_of_isInvertibleEdge ‹_› ((nerve.edgeMk tb).map F) htb)
  refine congrArg (F.app _) ?_
  exact ComposableArrows.ext₁ rfl rfl
    (((Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id tb))).symm)

end LabelledSemiInert

namespace commutativeModulesOver

variable (q) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The fibre of the modules over `A` at the empty set has one simplex in each dimension. -/
theorem subsingleton_fibre_zero (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}).obj d) := by
  refine ⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩
  have ha : ∀ z : (fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}).obj d,
      CommutativeModuleSimplex.algebra z.1.1 = SSet.const A ∧
        CommutativeModuleSimplex.chain z.1.1 = SSet.const (NFin.pt.{u} 0) := fun z => by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.1.2
    obtain ⟨g', hg'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2
    have key : ∀ (Z : SSet.{u}) (v : Z _⦋0⦌) (g : d.unop ⟶ ⦋0⦌),
        SSet.yonedaEquiv.symm (Z.map g.op v) = SSet.const v := fun Z v g => by
      obtain rfl : g = SimplexCategory.const d.unop ⦋0⦌ 0 := Subsingleton.elim _ _
      exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)
    exact ⟨((SSet.yonedaEquiv.symm_apply_apply _).symm.trans
        (congrArg SSet.yonedaEquiv.symm hg.symm)).trans (key _ A g),
      ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans
        (congrArg SSet.yonedaEquiv.symm hg'.symm)).trans (key _ _ g')⟩
  refine CommutativeModuleSimplex.ext ((ha x).2.trans (ha y).2.symm)
    ((ha x).1.trans (ha y).1.symm) fun Δ p p' hp => ?_
  have hnull : p.1.2 ∈ semiInertArrows.null.obj Δ := by
    intro i j
    have e := Functor.congr_obj (p.2.symm.trans (congrArg (fun ψ => ψ.app Δ p.1.1) (ha x).2)) i
    exact (Fin.cast (congrArg FinPtd.card e) j).elim0
  rw [CommutativeModuleSimplex.map_null _ Δ p hnull,
    CommutativeModuleSimplex.map_null _ Δ p' (hp ▸ hnull), (ha x).1, (ha y).1, hp]

/-- **The regular module is a unit object.** -/
theorem isUnitObject_regularModule [IsSymmetricMonoidal q]
    (h : commutativeModules.HasTransports q) (hA : IsSymmetricMonoidal (proj q A)) :
    SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, proj q A, hA⟩ (regularModule q A) := by
  let σ : ComposableArrows FinPtd.{u} 1 := (NFin.fold.{u} 0).edge
  let G := SemiInertOver.target σ ≫ algebraSection q A
  have hG : SemiInertOver.IsInertPreserving σ q G := by
    refine ⟨?_, fun a b g e hg => ?_⟩
    · rw [Category.assoc, (isOperadMap_algebraSection q A).1, Category.comp_id]
    · exact commutativeModules.isCoCartesianEdge_algebraPart (SSet.const A) g e hg
  let e : (commutativeModules q) _⦋1⦌ :=
    CommutativeModuleSimplex.ofNerve (SSet.const A) G hG fun m z _ => rfl
  have hmem : e ∈ (commutativeModulesOver q A).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map φ.op A)
        (Subsingleton.elim _ _))⟩
  let e' : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌ := ⟨e, hmem⟩
  have hc : IsCoCartesianEdge (proj q A) e' := by
    refine IsCoCartesianEdge.of_isPullback (isPullback_proj q A) ?_
    refine commutativeModules.isCoCartesianEdge_of_isTransport h e ?_
    refine (commutativeModules.isTransport_toNerve_iff (σ := σ) e rfl).1 ?_
    rw [show CommutativeModuleSimplex.toNerve e rfl = G from
      CommutativeModuleSimplex.toNerve_ofNerve _ _ _ _]
    exact LabelledSemiInert.isTransport_algebraSection A Fin.isEmpty'
  have hp : (proj q A).app _ e' = (NFin.fold.{u} 0).edge := SSet.yonedaEquiv.apply_symm_apply _
  have hδ : (commutativeModulesOver q A : SSet.{u}).δ 0 e' = (regularModule q A).1 := by
    refine Subtype.ext (CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' hp' => ?_)
    · refine SSet.yonedaEquiv.injective ?_
      refine ((SSet.δ_naturality_apply (commutativeModules.toFinPointed q) 0 e).trans ?_).trans
        (yonedaEquiv_const _).symm
      exact (congrArg (NFin.{u}.δ 0) hp).trans (NFin.fold.{u} 0).tgt_eq
    · exact comp_const _ _
    · exact congrArg (fun r => (semiInertArrows.target ≫ algebraSection q A).app Δ r.2) hp'
  have h₀ : (proj q A).app _ ((commutativeModulesOver q A : SSet.{u}).δ 1 e') = NFin.pt.{u} 0 := by
    refine (SSet.δ_naturality_apply (proj q A) 1 e').trans ?_
    rw [hp]
    exact (NFin.fold.{u} 0).src_eq
  let z : (fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}) _⦋0⦌ :=
    ⟨_, (vertex_mem_fibre_iff _ _ _).2 h₀⟩
  have hv : ∀ i j : Fin 2, (SimplexCategory.δ i).toOrderHom 0 = j →
      (commutativeModulesOver q A : SSet.{u}).δ i e' =
        (SSet.yonedaEquiv.symm e').app _ (stdSimplex.obj₀Equiv.symm j) := fun i j hij =>
    congrArg (fun φ => (commutativeModulesOver q A : SSet.{u}).map φ e') (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
        fin_cases k; exact hij))))
  refine ⟨SSet.const (regularModule q A), z,
    ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e', ⟨?_, fun x => ?_⟩, ?_, ?_⟩, rfl⟩
  · rw [Category.assoc]
    exact congrArg (snd _ _ ≫ ·)
      ((yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm hp))
  · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact hc
  · rw [← Category.assoc, show SSet.ι₀ ≫ snd (fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}) Δ[1] =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) from lift_snd _ _, SSet.const_comp, ← hv 1 0 rfl]
    ext d x
    have := subsingleton_fibre_zero q A d
    exact congrArg (fun y => (fibre (proj q A) (NFin.pt.{u} 0)).ι.app d y)
      (Subsingleton.elim ((fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op z) x)
  · rw [← Category.assoc, show SSet.ι₁ ≫ snd (fibre (proj q A) (NFin.pt.{u} 0) : SSet.{u}) Δ[1] =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) from lift_snd _ _, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const ((hv 0 1 rfl).symm.trans hδ)

end commutativeModulesOver

end InfinityCat
