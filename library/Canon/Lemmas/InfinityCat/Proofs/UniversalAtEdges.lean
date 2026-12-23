import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExtensionValues
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.StableSquares
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalTransports
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.InfinityCat.SectionsEquivalence
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges

/-!
# Universal arrows to restriction from universal arrows to the ends of edges

Sections over an edge of the base form, by their values at the start, a category equivalent to the
fibre there, and restriction to the end is then the transport.  So an arrow into the end of
sections over an edge that is universal to this restriction is universal to the transport, and a
morphism of sections with such components at the initial comma vertices is a universal arrow to
restriction.

## Main results

* `InfinityCat.MarkedPair.isUniversalTransport_of_sections`: the comparison at one edge.
* `InfinityCat.MarkedPair.isUniversalArrow_restriction_of_arrows`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K Z C : SSet.{u}} {q : E ⟶ S}

/-- Restriction restricts the families of sections. -/
theorem restriction_sectionsAt_family {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) (h : r ≫ v = u) :
    C ◁ restriction q r h ≫ sectionsAt.family q (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) =
      r ▷ _ ≫ sectionsAt.family q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← sectionFamily_eq_family, ← sectionFamily_eq_family]
  exact restriction_family r h

/-- The values of a map to sections over a map are the values of its family. -/
theorem comp_valueIn_ι {L : SSet.{u}} {v : K ⟶ S} (φ : L ⟶ sectionsOver q v) (c : K _⦋0⦌) :
    φ ≫ valueIn v q c rfl ≫ (fibre q (v.app _ c)).ι = lift (SSet.const c) (𝟙 L) ≫ K ◁ φ ≫
      sectionsAt.family q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [valueIn, Subcomplex.lift_ι, sectionFamily_eq_family, ← Category.assoc,
    ← Category.assoc (lift (SSet.const c) (𝟙 L))]
  refine congrArg (· ≫ _) ?_
  rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]

/-- The value of sections depends only on the vertex. -/
theorem valueIn_congr {v : K ⟶ S} {c c' : K _⦋0⦌} (hc : c = c') {s : S _⦋0⦌}
    (h : v.app _ c = s) (h' : v.app _ c' = s) : valueIn v q c h = valueIn v q c' h' := by
  subst hc
  rfl

/-- The cylinder of a restricted morphism of sections. -/
theorem cylinder_restriction {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) (h : r ≫ v = u)
    {a b : (sectionsOver q v) _⦋0⦌} (e : Edge a b) {a' b' : (sectionsOver q u) _⦋0⦌}
    (e' : Edge a' b') (he' : e'.edge = (restriction q r h).app _ e.edge) :
    sectionsAt.cylinder e' = r ▷ Δ[1] ≫ sectionsAt.cylinder e := by
  rw [sectionsAt.cylinder, he', ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, restriction_sectionsAt_family, whisker_exchange_assoc]

/-- A map of the interval with coCartesian edge has all edges coCartesian. -/
theorem isCoCartesianEdge_app_interval [Quasicategory S] (hq : InnerFibration q)
    {m : (Δ[1] : SSet.{u}) ⟶ E} (hm : IsCoCartesianEdge q (SSet.yonedaEquiv m))
    (e : (Δ[1] : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge q (m.app _ e) := by
  have hσ : ∀ i : Fin 2, IsCoCartesianEdge q (m.app _ (stdSimplex.const 1 i (op ⦋1⦌))) := fun i => by
    have h : stdSimplex.const.{u} 1 i (op ⦋1⦌) =
        (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i) := rfl
    rw [h, σ_naturality_apply]
    exact isCoCartesianEdge_σ hq _
  rcases Straightening.edge_interval_cases e with rfl | rfl | rfl
  · exact hσ 0
  · exact hσ 1
  · rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact hm

/-- **A universal arrow to the end of sections over an edge is a universal transport.**  If `a`
restricts along `α` to the sections `D₁`, an arrow universal to restriction to the end gives the
condition at `α`. -/
theorem isUniversalTransport_of_sections [Quasicategory S] (hq : IsCoCartesianFibration q)
    {g : (Δ[1] : SSet.{u}) ⟶ S} (a : K ⟶ E) (α : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K)
    {D₁ : (sectionsOver q g) _⦋0⦌}
    (hD : sectionsAt.value q _ _ D₁ = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a)
    {X₀ : (sectionsOver q (edgeEnd ≫ g)) _⦋0⦌}
    {e₀ : Edge X₀ ((restriction q edgeEnd (rfl : edgeEnd ≫ g = _)).app _ D₁)}
    (he₀ : IsUniversalArrow (restriction q edgeEnd (rfl : edgeEnd ≫ g = _)) e₀) :
    IsUniversalTransport q a α
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ sectionsAt.cylinder e₀) := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  have := fun {C : SSet.{u}} (v : C ⟶ S) => quasicategory_sectionsOver hq.1 v
  have := fun s : S _⦋0⦌ => quasicategory_fibre q s
  let γ : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let o : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let s : S _⦋0⦌ := g.app _ (o 0)
  let V₀ := valueIn g q (o 0) (rfl : g.app _ (o 0) = _)
  let V₁ := valueIn g q (o 1) (rfl : g.app _ (o 1) = _)
  let G₁ := restriction q edgeEnd (rfl : edgeEnd ≫ g = edgeEnd ≫ g)
  have happ : ∀ i : Fin 2, (SSet.const (o i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ pt = o i :=
    fun i => const_app_vertex _ _
  -- the values at the ends
  have hE : ∀ i : Fin 2, ((SSet.const (o i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g).app _ pt =
      g.app _ (o i) := fun i => by rw [NatTrans.comp_app_apply, happ]
  have hV₁ : G₁ ≫ valueIn (edgeEnd ≫ g) q pt (hE 1) = V₁ :=
    (restriction_comp_valueIn _ _ _ _).trans (valueIn_congr (happ 1) _ _)
  have hisoV : ∀ {v : (Δ[0] : SSet.{u}) ⟶ S} {s : S _⦋0⦌} (h : v.app _ pt = s),
      IsIso (valueIn v q pt h) := by
    intro v s h
    subst h
    exact isIso_sectionsOverValue hq.1 v
  have hV₀e : IsEquivalence V₀ := isEquivalence_sectionsOverValue_start hq g
  -- the transport, as sections over the edge
  obtain ⟨P, hP, hP₀, hPc⟩ := hq.exists_transport_cylinder (fibre q s).ι (snd _ _ ≫ g)
    (by rw [ι₀_snd_assoc, const_comp, fibre_ι_comp])
  obtain ⟨φ, hφ⟩ := exists_sectionsOver_transport hq.1 P hP hPc
  have hval : ∀ (i : Fin 2), φ ≫ valueIn g q (o i) rfl ≫ (fibre q _).ι =
      lift (𝟙 _) (SSet.const (o i)) ≫ P := fun i => by
    rw [comp_valueIn_ι, hφ, lift_braiding_hom_assoc]
  have hφ₀ : φ ≫ V₀ = 𝟙 _ := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, Category.id_comp]
    exact (hval 0).trans hP₀
  have hφe : IsEquivalence φ :=
    IsEquivalence.of_comp_right hV₀e (by rw [hφ₀]; exact isEquivalence_of_isIso _)
  -- the value at the start and its transport
  let A : (fibre q s : SSet.{u}) _⦋0⦌ := V₀.app _ D₁
  have hA₁ : (sectionsAt.value q _ _ D₁).app _ (o 0) = A.1 :=
    (sectionsOverValue_app_val (o 0) D₁).symm
  have hend : ∀ i : Fin 2, (SSet.const (o i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ γ =
      lift (𝟙 _) (SSet.const (o i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [γ])
  have hA : ι₀ ≫ α ≫ a = SSet.const A.1 := by
    change lift (𝟙 _) (SSet.const (o 0)) ≫ _ = _
    rw [← hend, Category.assoc, ← hD, const_comp, hA₁]
  have hg : γ ≫ α ≫ a ≫ q = g := by
    have h := sectionsAt.value_comp D₁
    rw [hD, sectionsAt.base, lift_fst_assoc, Category.id_comp] at h
    simpa only [γ, Category.assoc] using h
  -- the link, as a morphism of sections
  let h : (Δ[1] : SSet.{u}) ⟶ E := lift (SSet.const A) (𝟙 _) ≫ P
  let h' : (Δ[1] : SSet.{u}) ⟶ E := γ ≫ α ≫ a
  have hh : h ≫ q = g := by rw [Category.assoc, hP, lift_snd_assoc, Category.id_comp]
  have hh' : h' ≫ q = g := by simpa only [h', Category.assoc] using hg
  have h₀ : h'.app _ (o 0) = h.app _ (o 0) := by
    have e₁ : (SSet.const (o 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ h = SSet.const A.1 := by
      simp only [h]
      rw [comp_lift_assoc, comp_const, Category.comp_id,
        show lift (SSet.const A) (SSet.const (o 0)) = (SSet.const A : (Δ[0] : SSet.{u}) ⟶ _) ≫ ι₀
          from CartesianMonoidalCategory.hom_ext _ _
            (by rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id])
            (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const]),
        Category.assoc, hP₀, const_comp]
      rfl
    rw [app_eq_of_const_comp e₁, show h' = _ from hD.symm, hA₁]
  have hc : IsCoCartesianEdge q (SSet.yonedaEquiv h) := hPc A
  have hc' : IsCoCartesianEdge q (SSet.yonedaEquiv h') := by
    rw [show h' = _ ≫ sectionsAt.value q _ _ D₁ from hD.symm.trans (Category.id_comp _).symm,
      SSet.yonedaEquiv_comp]
    exact sectionsAt.isCoCartesianEdge_value D₁ _
  obtain ⟨L, hL, -⟩ := hq.exists_transportLink g h h' hh hh' h₀ hc hc'
  obtain ⟨ψ', hψ'⟩ := sectionsAt.exists_lift (q := q) (G := fst (Δ[1] : SSet.{u}) Δ[0] ≫ g)
    (t := pt) (L := (Δ[1] : SSet.{u})) ((β_ _ _).hom ≫ L)
    (by rw [Category.assoc, hL.1, braiding_hom_snd_assoc, sectionsAt.base, lift_fst_assoc,
      Category.id_comp])
    (fun y e => by
      refine isCoCartesianEdge_app_interval hq.1 ?_ e
      rw [lift_braiding_hom_assoc]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      change IsCoCartesianEdge q (SSet.yonedaEquiv (endIncl i (Δ[1] : SSet.{u}) ≫ L))
      fin_cases i
      · exact hL.2.2.1.symm ▸ hc
      · exact hL.2.2.2.symm ▸ hc')
  have hψend : ∀ i : Fin 2, (Δ[1] : SSet.{u}) ◁ (SSet.const (o i) ≫ ψ' : Δ[0] ⟶ _) ≫
      sectionsAt.family q (fst (Δ[1] : SSet.{u}) Δ[0] ≫ g) pt =
        fst _ _ ≫ endIncl i (Δ[1] : SSet.{u}) ≫ L := fun i => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ', ← Category.assoc,
      ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ L) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]; rfl) (by simp)
  have hψ₀ : ψ'.app _ (o 0) = φ.app _ A := by
    refine app_eq_of_const_comp (sectionsAt.hom_ext ((hψend 0).trans ?_))
    rw [hL.2.2.1, show (SSet.const (φ.app _ A) : (Δ[0] : SSet.{u}) ⟶ _) = SSet.const A ≫ φ from
        (const_comp _ _).symm, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      hφ, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ P) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
  have hψ₁ : ψ'.app _ (o 1) = D₁ := by
    refine app_eq_of_const_comp (sectionsAt.hom_ext ((hψend 1).trans ?_))
    rw [hL.2.2.2, sectionsAt.whiskerLeft_const_family, hD]
  let ψ : Edge (φ.app _ A) D₁ := Edge.mk (SSet.yonedaEquiv ψ')
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]; exact hψ₀))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]; exact hψ₁))
  have hψi : IsInvertibleEdge ψ := by
    refine hV₀e.isInvertibleEdge_of_map ψ (isInvertibleEdge_of_edge_eq (f := Edge.id A) ?_
      (isInvertibleEdge_id A))
    have h' : ψ' ≫ V₀ = SSet.const A := by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, comp_valueIn_ι, hψ', lift_braiding_hom_assoc,
        const_comp]
      exact hL.2.1.trans (congrArg SSet.const (h₀.symm.trans (show h'.app _ (o 0) = A.1 by
        rw [show h' = _ from hD.symm, hA₁])))
    change _ = V₀.app _ (SSet.yonedaEquiv ψ')
    rw [← SSet.yonedaEquiv_comp, h', yonedaEquiv_const_one]
    rfl
  obtain ⟨I⟩ := hψi.nonempty_invStruct
  -- universality, in the fibre at the end
  have hiso₁ := hisoV (v := edgeEnd ≫ g) (hE 1)
  let b := valueIn (edgeEnd ≫ g) q pt (hE 1)
  have hb : IsEquivalence b := isEquivalence_of_isIso _
  let e₁ : Edge (b.app _ X₀) (V₁.app _ D₁) :=
    (e₀.map b).ofEq rfl (congrArg (fun r => r.app _ D₁) hV₁)
  have he₁ : IsUniversalArrow V₁ e₁ := by
    have key : ∀ {V : sectionsOver q g ⟶ (fibre q (g.app _ (o 1)) : SSet.{u})} (_ : G₁ ≫ b = V)
        (e : Edge (b.app _ X₀) (V.app _ D₁)), e.edge = b.app _ e₀.edge → IsUniversalArrow V e := by
      intro V hV e he
      subst hV
      rw [show e = e₀.map b from Edge.ext he]
      exact IsUniversalArrow.comp_of_compStruct (G := b) (H := G₁) (e₁ := Edge.id (b.app _ X₀))
        (isUniversalArrow_id_of_isHomotopyEquivalence b fun y =>
          isFullyFaithful_iff.1 hb.isFullyFaithful_mapSpace X₀ y)
        he₀ (Edge.CompStruct.idComp _)
    exact key hV₁ e₁ rfl
  obtain ⟨e₂, he₂⟩ := TwoCells.exists_homMk_eq
    (E := (fibre q (g.app _ (o 1)) : SSet.{u}))
    (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk (I.inv.map V₁).toTruncated)
  have : IsIso (HomotopyCategory.homMk I.inv.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      ⟨ψ, ψ, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩)
  have hu₂ : IsUniversalArrow V₁ e₂ := he₁.of_homMk_eq I.inv he₂.symm
  have hu₃ : IsUniversalArrow (φ ≫ V₁) (d := A) e₂ := hu₂.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence φ fun y =>
      isFullyFaithful_iff.1 hφe.isFullyFaithful_mapSpace A y)
    ((Edge.map_id (φ.app _ A) V₁).symm ▸ Edge.CompStruct.compId e₂)
  have hcomp : HomotopyCategory.homMk e₂.toTruncated ≫
      HomotopyCategory.homMk (ψ.map V₁).toTruncated = HomotopyCategory.homMk e₁.toTruncated := by
    refine (congrArg (· ≫ _) he₂).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
    refine (HomotopyCategory.homMk_comp_homMk (I.invHomId.map V₁).toTruncated).trans ?_
    exact (congrArg (fun t => HomotopyCategory.homMk (Edge.toTruncated t)) (Edge.map_id _ _)).trans
      (HomotopyCategory.homMk_id _)
  have hη : e₁.edge.1 = SSet.yonedaEquiv (γ ≫ sectionsAt.cylinder e₀) := by
    change ((valueIn (edgeEnd ≫ g) q pt (hE 1)).app _ e₀.edge).1 = _
    have hc : ∀ {s : S _⦋0⦌} (h : (edgeEnd ≫ g).app _ pt = s),
        ((valueIn (edgeEnd ≫ g) q pt h).app _ e₀.edge).1 =
          SSet.yonedaEquiv (γ ≫ sectionsAt.cylinder e₀) := by
      intro s h
      subst h
      rw [show γ = lift (SSet.const pt) (𝟙 _) from
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [γ]),
        ← comp_valueIn_ι, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rfl
    exact hc _
  have hθ : (ψ.map V₁).edge.1 = SSet.yonedaEquiv (ι₁ ≫ L) := by
    have h₁ : ψ' ≫ V₁ ≫ (fibre q _).ι = ι₁ ≫ L := by
      rw [comp_valueIn_ι, hψ', lift_braiding_hom_assoc]
      rfl
    rw [← h₁, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    rfl
  exact ⟨s, g.app _ (o 1), P, φ ≫ V₁, A, b.app _ X₀, V₁.app _ D₁, e₁, ψ.map V₁, e₂, L,
    by rw [hg]; exact hP, hP₀, hPc, (Category.assoc _ _ _).trans (hval 1), hA, hη,
    by rw [hg]; exact hL, hθ, hu₃, (TwoCells.nonempty_compStruct_iff _ _ _).2 hcomp⟩

/-- **Universal arrows to restriction from universal arrows to the ends of edges.**  If every
vertex of `K` has an initial comma vertex at whose arrow `α` the component of `e` at the point is
a universal arrow to restriction of sections over `α` to their end, `e` is a universal arrow to
restriction. -/
theorem isUniversalArrow_restriction_of_arrows [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) {v : K ⟶ S} (z : Z ⟶ K) {d : (sectionsOver q v) _⦋0⦌}
    {W : (sectionsOver q (z ≫ v)) _⦋0⦌} (e : Edge W ((restriction q z rfl).app _ d))
    (h : ∀ y : K _⦋0⦌, ∃ (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (w : Δ[0] ⟶ Z)
      (hg : SSet.const y = g ≫ source K)
      (hw : g ≫ target K = w ≫ z) (α : (Δ[1] : SSet.{u}) ⟶ K)
      (_ : α = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ toHomotopy g)
      (hw' : w ≫ z = edgeEnd ≫ α),
      SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
        ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
          Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z) ∧
      IsUniversalAlong (restriction q α (rfl : α ≫ v = _))
        (restriction q w ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hw').trans
          (Category.assoc _ _ _)) : w ≫ z ≫ v = edgeEnd ≫ α ≫ v))
        (restriction q edgeEnd (rfl : edgeEnd ≫ α ≫ v = _)) e) :
    IsUniversalArrow (restriction q z rfl) e := by
  have := fun {C : SSet.{u}} (v : C ⟶ S) => quasicategory_sectionsOver hq.1 v
  refine sectionsAt.isUniversalArrow_of_transports hq (restriction_sectionsAt_family z rfl) e
    fun y => ?_
  obtain ⟨g, w, hg, hw, α, hα, hw', hl, e', he', hu⟩ := h y
  refine ⟨g, w, hg, hw, hl, ?_⟩
  rw [← cylinder_restriction w _ e e' he']
  refine isUniversalTransport_of_sections hq _ _ ?_ hu
  rw [value_restriction α rfl, hα, Category.assoc]

end InfinityCat.MarkedPair
