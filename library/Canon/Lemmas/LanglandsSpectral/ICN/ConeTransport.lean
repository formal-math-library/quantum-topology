import Canon.Lemmas.InfinityCat.TowerLifts
import Canon.Lemmas.LanglandsSpectral.LS.CospanTransport

/-!
# Transport from the apex of a cone along which a left fibration is local

Let a left fibration be local along a cone over a cospan `l → o ← r`.  If transport from `r` to
`o` is full, so is that from the apex to `l`: an edge over `l` and a lift of its image over `o` to
one over `r` with given ends make an edge of maps out of the cospan.  Along a cone over a tower,
when all transports down the tower are full, transport from the apex to the stage `0` is injective
on components: the edges lift stage by stage and maps out of the tower are their limit.

## Main results

* `LanglandsSpectral.full_isTransport_apex`
* `LanglandsSpectral.π₀_mk_eq_of_transports_tower`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory InfinityCat.mapOver HomotopicalAlgebra
open HigherCat (hoMap hoVertex edgeHom)
open SSet (leftFibrations hoObj edgeClass cospanVertex leftLeg rightLeg Subcomplex)
open SSet.Truncated (HomotopyCategory)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

/-- Along a left fibration of Kan complexes that is full on homotopy categories, an edge between
the images of two points is the image of an edge between them. -/
theorem exists_edge_lift_of_full {A C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex C]
    {p : A ⟶ C} (hp : leftFibrations p) [(hoMap p).Full] {x x' : A _⦋0⦌}
    (γ : SSet.Edge (p.app _ x) (p.app _ x')) :
    ∃ δ : SSet.Edge x x', p.app _ δ.edge = γ.edge := by
  obtain ⟨m, hm⟩ := (hoMap p).map_surjective (X := hoVertex x) (Y := hoVertex x') (edgeHom γ)
  obtain ⟨δ₀, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (SSet.Edge.id (p.app _ x)) γ (δ₀.map p)).2
    ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans ((Category.id_comp _).trans hm.symm))
  obtain ⟨τ, h₂, h₁, hτ⟩ := hp.exists_triangle (SSet.Edge.id x).edge δ₀.edge s.simplex
    ((SSet.Edge.id x).src_eq.trans δ₀.src_eq.symm)
    (s.d₂.trans ((SSet.Edge.id_edge _).trans
      ((SSet.σ_naturality_apply p 0 x).symm.trans
        (congrArg (p.app _) (SSet.Edge.id_edge x).symm))))
    s.d₁
  refine ⟨SSet.Edge.mk (A.δ 0 τ)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (A.δ 0) h₂).trans (SSet.Edge.id x).tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (A.δ 0) h₁).trans δ₀.tgt_eq)), ?_⟩
  exact (SSet.δ_naturality_apply p 0 τ).trans ((congrArg (C.δ 0) hτ).trans s.d₀)

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B} {T : SSet.{u}}

/-- **Over a cospan the leg to one foot is full** when the leg from the other is. -/
theorem full_isTransport_apex (d : T ⟶ B) (i : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ T)
    {t : T _⦋0⦌} (hW : leftFibrations W.hom)
    (hj : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T))
    (al : SSet.Edge t (i.app _ (cospanVertex WalkingCospan.left)))
    {Φ : FibreHo W ((i ≫ d).app _ (cospanVertex WalkingCospan.right)) ⥤
      FibreHo W ((i ≫ d).app _ (cospanVertex WalkingCospan.one))}
    (hΦ : IsTransport (edgeClass (cospanEdgeRight.map (i ≫ d))) Φ) [Φ.Full]
    {Ψ : FibreHo W (d.app _ t) ⥤ FibreHo W ((i ≫ d).app _ (cospanVertex WalkingCospan.left))}
    (hΨ : IsTransport (edgeClass (al.map d)) Ψ) : Ψ.Full := by
  let D := i ≫ d
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hW b
  obtain ⟨⟨vl, hvl, aL⟩, ⟨vr, hvr, aR⟩, vo, hvo, ao⟩ := SSet.exists_leg_vertices.{u}
  have hLO : Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ leftLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  have hRO : Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ rightLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  let rL := precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)) hLO W.hom
  let rR := precomp (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)) hRO W.hom
  let voR := (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)).app _ vo
  have hl : (leftLeg.ι ≫ D).app _ vl = D.app _ (cospanVertex WalkingCospan.left) :=
    congrArg (D.app (op ⦋0⦌)) hvl
  have hr : (rightLeg.ι ≫ D).app _ vr = D.app _ (cospanVertex WalkingCospan.right) :=
    congrArg (D.app (op ⦋0⦌)) hvr
  have ho : ((leftLeg.{u} ⊓ rightLeg).ι ≫ D).app _ vo = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  have hoR : (rightLeg.ι ≫ D).app _ voR = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  -- restriction from the leg of the full transport is full
  obtain ⟨b, hb⟩ := exists_edge_objectSubcomplex rfl (x := vr) (y := voR)
    (cospanEdgeRight.ofEq hvr.symm hvo.symm)
  have heb : diagramEdge (rightLeg.ι ≫ D) b hr hoR = cospanEdgeRight.map D :=
    SSet.Edge.ext (congrArg (D.app (op ⦋1⦌)) hb)
  have : (hoMap (evalTo W.hom hr)).IsEquivalence :=
    isEquivalence_hoMap (isWeakEquivalence_evalTo hW hr aR)
  have : (hoMap (evalTo W.hom ho)).IsEquivalence :=
    isEquivalence_hoMap (isWeakEquivalence_evalTo hW ho ao)
  obtain ⟨iR⟩ : Nonempty (hoMap (evalTo W.hom hr) ⋙ Φ ≅ hoMap rR ⋙ hoMap (evalTo W.hom ho)) := by
    obtain ⟨j⟩ := (heb ▸ hΦ).nonempty_iso_diagram hW (rightLeg.ι ≫ D) b hr hoR
    rw [← hoMap_comp, precomp_evalTo W.hom _ hRO (rfl : _ = voR) hoR ho]
    exact ⟨j⟩
  have : (hoMap rR ⋙ hoMap (evalTo W.hom ho)).Full := Functor.Full.of_iso iR
  have : (hoMap rR).Full := Functor.Full.of_comp_faithful (hoMap rR) (hoMap (evalTo W.hom ho))
  -- so the restriction of maps out of the cospan to the other leg is full
  have sq := isPullback_precomp_union W.hom D SSet.leftLeg_sup_rightLeg hLO hRO
  let pL := precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) W.hom
  let pR := precomp rightLeg.ι (rfl : rightLeg.ι ≫ D = _) W.hom
  have hw := fun n (z : (mapOver D W.hom).obj n) ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) z
  have : (hoMap pL).Full :=
    { map_surjective := fun {X Y} α => by
        obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective X
        obtain ⟨z', rfl⟩ := HomotopyCategory.mk_surjective Y
        obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq
          (x := pL.app _ z) (y := pL.app _ z') α
        obtain ⟨δ, hδ⟩ := exists_edge_lift_of_full (hW.leftFibrations_precomp _ hRO)
          ((a.map rL).ofEq (hw _ z) (hw _ z'))
        obtain ⟨ζ, hζ₁, hζ₂⟩ := Limits.Types.exists_of_isPullback (sq.app (op ⦋1⦌))
          a.edge δ.edge hδ.symm
        have hface : ∀ (j : Fin 2) (w : (mapOver D W.hom) _⦋0⦌),
            (mapOver (leftLeg.ι ≫ D) W.hom).δ j a.edge = pL.app _ w →
              (mapOver (rightLeg.ι ≫ D) W.hom).δ j δ.edge = pR.app _ w →
                (mapOver D W.hom).δ j ζ = w := fun j w h₁ h₂ ↦
          Types.ext_of_isPullback (sq.app (op ⦋0⦌))
            ((SSet.δ_naturality_apply pL j ζ).trans ((congrArg _ hζ₁).trans h₁))
            ((SSet.δ_naturality_apply pR j ζ).trans ((congrArg _ hζ₂).trans h₂))
        let e : SSet.Edge z z' := SSet.Edge.mk ζ (hface 1 z a.src_eq δ.src_eq)
          (hface 0 z' a.tgt_eq δ.tgt_eq)
        refine ⟨edgeHom e, ?_⟩
        exact congrArg (fun f : SSet.Edge _ _ ↦ HomotopyCategory.homMk f.toTruncated)
          (SSet.Edge.ext hζ₁ : e.map pL = a) }
  -- and the transport is conjugate to it
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence] at hj
  let pi := precomp i (rfl : i ≫ d = D) W.hom
  have : (hoMap pi).IsEquivalence := isEquivalence_hoMap hj
  have : (hoMap (evalTo W.hom hl)).IsEquivalence :=
    isEquivalence_hoMap (isWeakEquivalence_evalTo hW hl aL)
  have : (hoMap (evalTo W.hom (rfl : d.app _ t = _))).IsEquivalence :=
    isEquivalence_hoMap (isWeakEquivalence_evalTo hW rfl ht)
  obtain ⟨j⟩ := hΨ.nonempty_iso_diagram hW d al rfl rfl
  have hev : evalTo W.hom (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.left)) = _) =
      pi ≫ pL ≫ evalTo W.hom hl :=
    ((congrArg (_ ≫ ·) (precomp_evalTo W.hom leftLeg.ι rfl hvl rfl hl)).trans
      (precomp_evalTo W.hom i rfl rfl rfl rfl)).symm
  have hK : (hoMap (evalTo W.hom
      (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.left)) = _))).Full := by
    have : (hoMap pi ⋙ hoMap pL ⋙ hoMap (evalTo W.hom hl)).Full :=
      @Functor.Full.comp _ _ _ _ _ _ (hoMap pi) (hoMap pL ⋙ hoMap (evalTo W.hom hl)) inferInstance
        (@Functor.Full.comp _ _ _ _ _ _ (hoMap pL) (hoMap (evalTo W.hom hl)) inferInstance
          inferInstance)
    exact @Functor.Full.of_iso _ _ _ _ _ _ this (eqToIso ((congrArg hoMap hev).trans
      ((hoMap_comp pi _).trans (congrArg (hoMap pi ⋙ ·) (hoMap_comp pL _)))).symm)
  exact @full_of_iso_comp _ _ _ _ _ _ (hoMap (evalTo W.hom (rfl : d.app _ t = _))) _ _ _ j hK

omit [SSet.Quasicategory B] in
/-- Maps out of the index of a tower are in one component when their values at `0` are and the
restrictions down the stages are full. -/
theorem π₀_mk_eq_of_full_restrict (y : TowerSections.index.{u} ⟶ B) (hW : leftFibrations W.hom)
    (hfull : ∀ n : ℕ, (hoMap (TowerSections.restrict y W.hom (Nat.le_succ n))).Full)
    {z z' : (mapOver y W.hom) _⦋0⦌}
    (h₀ : SSet.π₀.mk ((evalTo W.hom (rfl : y.app _ (TowerSections.vertex 0) = _)).app _ z) =
      SSet.π₀.mk ((evalTo W.hom (rfl : y.app _ (TowerSections.vertex 0) = _)).app _ z')) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hW b
  let π : ∀ n, mapOver y W.hom ⟶ TowerSections.stageSections y W.hom n := fun n ↦
    precomp (TowerSections.stage n).ι rfl W.hom
  have hπ : ∀ n, π (n + 1) ≫ TowerSections.restrict y W.hom (Nat.le_succ n) = π n := fun n ↦
    (TowerSections.cone y W.hom).w (homOfLE (Nat.le_succ n)).op
  have hr : ∀ n (w : (mapOver y W.hom) _⦋0⦌),
      (TowerSections.restrict y W.hom (Nat.le_succ n)).app _ ((π (n + 1)).app _ w) =
        (π n).app _ w := fun n w ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hπ n) (op ⦋0⦌)) w
  -- an edge over the stage zero
  let e₀ := evalTo W.hom (rfl : ((TowerSections.stage.{u} 0).ι ≫ y).app _ (TowerSections.top 0) = _)
  have he₀ : HigherCat.IsWeakEquivalence e₀ := isWeakEquivalence_evalTo hW rfl
    (by rw [← SSet.yonedaEquiv_symm_zero]; exact TowerSections.leftAnodyne_top 0)
  have hev : π 0 ≫ e₀ = evalTo W.hom (rfl : y.app _ (TowerSections.vertex 0) = _) :=
    precomp_evalTo W.hom _ rfl rfl rfl rfl
  obtain ⟨γ₀⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ (he₀.bijective_mapπ₀.1
    (show SSet.mapπ₀ e₀ (SSet.π₀.mk ((π 0).app _ z)) =
        SSet.mapπ₀ e₀ (SSet.π₀.mk ((π 0).app _ z')) by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact (congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) z)) hev).trans (h₀.trans
        (congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) z')) hev).symm)))
  -- its lifts stage by stage
  have step : ∀ n (γ : SSet.Edge ((π n).app _ z) ((π n).app _ z')),
      ∃ γ' : SSet.Edge ((π (n + 1)).app _ z) ((π (n + 1)).app _ z'),
        (TowerSections.restrict y W.hom (Nat.le_succ n)).app _ γ'.edge = γ.edge := fun n γ ↦
    have := hfull n
    have hl : leftFibrations (TowerSections.restrict y W.hom (Nat.le_succ n)) :=
      hW.leftFibrations_precomp _ (by rfl)
    exists_edge_lift_of_full hl (γ.ofEq (hr n z).symm (hr n z').symm)
  choose next hnext using step
  let γ : ∀ n, SSet.Edge ((π n).app _ z) ((π n).app _ z') := fun n ↦ Nat.rec γ₀ next n
  -- their limit
  let c : Cone (TowerSections.tower y W.hom) :=
    { pt := Δ[1]
      π := NatTrans.ofOpSequence (fun n ↦ SSet.yonedaEquiv.symm (γ n).edge) fun n ↦ by
        refine (Category.id_comp _).trans ?_
        refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm
        exact congrArg SSet.yonedaEquiv.symm (hnext n (γ n)).symm }
  let hlim := TowerSections.isLimitCone y W.hom
  have hend : ∀ (j : Fin 2) (w : (mapOver y W.hom) _⦋0⦌),
      (∀ n, (TowerSections.stageSections y W.hom n).δ j (γ n).edge = (π n).app _ w) →
      (mapOver y W.hom).δ j (SSet.yonedaEquiv (hlim.lift c)) = w := by
    intro j w hj
    refine SSet.yonedaEquiv.symm.injective ?_
    refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm.trans
      ((congrArg (SSet.stdSimplex.δ j ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_)
    refine hlim.hom_ext fun n ↦ ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (SSet.stdSimplex.δ j ≫ ·) (hlim.fac c n)).trans ?_)
    exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm (hj n.unop)).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (hlim.lift c))
    (hend 1 z fun n ↦ (γ n).src_eq) (hend 0 z' fun n ↦ (γ n).tgt_eq))

/-- **Over a tower components at the apex are those at the stage zero** of points with one image
there, when transports down the tower are full. -/
theorem π₀_mk_eq_of_transports_tower (d : T ⟶ B) (i : TowerSections.index.{u} ⟶ T) {t : T _⦋0⦌}
    (hW : leftFibrations W.hom)
    (hj : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T))
    (a₀ : SSet.Edge t (i.app _ (TowerSections.vertex 0)))
    (hfull : ∀ (n : ℕ) (e : SSet.Edge ((i ≫ d).app _ (TowerSections.vertex (n + 1)))
        ((i ≫ d).app _ (TowerSections.vertex n))),
      e.edge = (i ≫ d).app _ (TowerSections.edge n) →
        ∀ Φ, IsTransport (W := W) (edgeClass e) Φ → Φ.Full)
    {x x' : (pullback W.hom (SSet.const (X := Δ[0]) (d.app _ t))) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0])
      ((i ≫ d).app _ (TowerSections.vertex 0)))) _⦋0⦌}
    (hx : Transports (edgeClass (a₀.map d)) x y) (hx' : Transports (edgeClass (a₀.map d)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  let D := i ≫ d
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hW b
  -- restriction down the stages is full
  have hres : ∀ n, (hoMap (TowerSections.restrict D W.hom (Nat.le_succ n))).Full := fun n ↦ by
    let j := Subcomplex.homOfLE (TowerSections.stage_mono.{u} (Nat.le_succ n))
    let ht : ((TowerSections.stage (n + 1)).ι ≫ D).app _ (TowerSections.top (n + 1)) =
        D.app _ (TowerSections.vertex (n + 1)) := rfl
    let hn : ((TowerSections.stage (n + 1)).ι ≫ D).app _ (j.app _ (TowerSections.top n)) =
        D.app _ (TowerSections.vertex n) := rfl
    let a : SSet.Edge (TowerSections.top.{u} (n + 1)) (j.app _ (TowerSections.top n)) :=
      SSet.Edge.mk ⟨TowerSections.edge n, (TowerSections.mem_stage_iff _ _).2 le_rfl⟩
        (Subtype.ext (TowerSections.δ₁_edge n)) (Subtype.ext (TowerSections.δ₀_edge n))
    obtain ⟨Φ, hΦ⟩ := exists_isTransport hW (edgeClass (diagramEdge _ a ht hn))
    have := hfull n _ rfl Φ hΦ
    obtain ⟨k⟩ := hΦ.nonempty_iso_diagram hW _ a ht hn
    rw [← precomp_evalTo W.hom j rfl (rfl : _ = j.app _ (TowerSections.top n)) hn
      (rfl : ((TowerSections.stage n).ι ≫ D).app _ (TowerSections.top n) = _), hoMap_comp] at k
    have : (hoMap (evalTo W.hom ht)).IsEquivalence := isEquivalence_hoMap
      (isWeakEquivalence_evalTo hW ht
        (by rw [← SSet.yonedaEquiv_symm_zero]; exact TowerSections.leftAnodyne_top _))
    have hE : (hoMap (evalTo W.hom (rfl : ((TowerSections.stage n).ι ≫ D).app _
        (TowerSections.top n) = _))).IsEquivalence := isEquivalence_hoMap
      (isWeakEquivalence_evalTo hW rfl
        (by rw [← SSet.yonedaEquiv_symm_zero]; exact TowerSections.leftAnodyne_top _))
    exact @Functor.Full.of_comp_faithful _ _ _ _ _ _ _ _ (Functor.Full.of_iso k) hE.faithful
  -- sections over the cone through the two points
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence] at hj
  have ht' := isWeakEquivalence_evalTo hW (rfl : d.app _ t = _) ht
  obtain ⟨ζ, hζ⟩ := ht'.bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨ζ, rfl⟩ := SSet.π₀.mk_surjective ζ
  obtain ⟨ζ', hζ'⟩ := ht'.bijective_mapπ₀.2 (SSet.π₀.mk x')
  obtain ⟨ζ', rfl⟩ := SSet.π₀.mk_surjective ζ'
  rw [SSet.mapπ₀_mk] at hζ hζ'
  have hz : ∀ w, SSet.π₀.mk ((evalTo W.hom (rfl : d.app _ t = _)).app _ w) = SSet.π₀.mk x ∨
      SSet.π₀.mk ((evalTo W.hom (rfl : d.app _ t = _)).app _ w) = SSet.π₀.mk x' →
      SSet.π₀.mk y = SSet.π₀.mk ((evalTo W.hom
        (rfl : D.app _ (TowerSections.vertex 0) = _)).app _ ((precomp i rfl W.hom).app _ w)) := by
    intro w hw
    refine Eq.trans ?_ (congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) w))
      (precomp_evalTo W.hom i (rfl : i ≫ d = D) rfl
        (rfl : d.app _ (i.app _ (TowerSections.vertex 0)) = _) rfl)).symm
    rcases hw with hw | hw
    exacts [hx.π₀_mk_eq hW ((transports_evalTo d a₀ rfl rfl w).congr hW hw rfl),
      hx'.π₀_mk_eq hW ((transports_evalTo d a₀ rfl rfl w).congr hW hw rfl)]
  have key := π₀_mk_eq_of_full_restrict D hW hres
    ((hz ζ (Or.inl hζ)).symm.trans (hz ζ' (Or.inr hζ')))
  have := hj.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ ζ).trans (key.trans (SSet.mapπ₀_mk _ ζ').symm))
  exact hζ.symm.trans ((congrArg (SSet.mapπ₀ (evalTo W.hom (rfl : d.app _ t = _))) this).trans hζ')

end LanglandsSpectral

end
