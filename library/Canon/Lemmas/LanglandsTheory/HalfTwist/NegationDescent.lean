import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationFamily

/-!
# Descent of negation along an equivalence of sheaves

Let a map of prestacks carry a homotopy of the identity to one of the identity and give an
equivalence of sheaves.  If on the source a family of modules is twisted by signs that the
homotopy changes by the crossing of the interval, its sheaf comes from a sheaf on the target that
the loops of the homotopy negate, since two endomorphisms of a sheaf that agree after an
equivalence are homotopic.

## Main definitions and results

* `LanglandsTheory.parameterFamily h`: the endomorphisms of all sheaves of a homotopy.
* `LanglandsTheory.parameterFamily_eq_negFamily`: at a twisted sheaf they are negation.
* `LanglandsTheory.exists_negated_preimage`: the descended sheaf.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (homMk)
open LanglandsTheory.SignTwist (Signs signOf signsAt crossingSigns negFamily twist)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {W Y : Prestack k}

/-- The homotopy of dg points followed by a map. -/
theorem dgPointsHomotopy_comp_dgPointsMap (g : W ⟶ Y) {h' : W.points ⊗ Δ[1] ⟶ W.points}
    (hh' : h' ≫ W.proj = fst _ _ ≫ W.proj) {h : Y.points ⊗ Δ[1] ⟶ Y.points}
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) (e : h' ≫ Hom.points g = Hom.points g ▷ Δ[1] ≫ h) :
    dgPointsHomotopy h' hh' ≫ dgPointsMap g = dgPointsMap g ▷ Δ[1] ≫ dgPointsHomotopy h hh := by
  ext d ⟨z, t⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e d)
    ((z.1.1, t) : (W.points ⊗ Δ[1]).obj d)

variable [Algebra ℚ k]

/-- A coCartesian family of single modules over the dg points is the family of a sheaf. -/
theorem exists_sectionMap_eq (s : (dgPoints W : SSet.{u + 1}) ⟶ moduleFamily k)
    (ha : s ≫ moduleFamilyToAlgebra k = dgPoints.algebra W)
    (hn : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (hc : ∀ a, IsCoCartesianEdge (moduleFamilyProj k) (s.app _ a)) :
    ∃ G : (QCoh W : SSet.{u + 1}) _⦋0⦌, sectionMap W G = s := by
  obtain ⟨l, hf⟩ : ∃ l : (Δ[0] : SSet.{u + 1}) ⟶ (QCoh W : SSet.{u + 1}),
      (dgPoints W : SSet.{u + 1}) ◁ l ≫ qcohFamily W = fst _ _ ≫ s :=
    MarkedPair.exists_hom_sectionsAt (q := moduleFamilyProj k)
    (g := dgPoints.algebra W ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (L := (Δ[0] : SSet.{u + 1})) (fst _ _ ≫ s) (by
      rw [Category.assoc]
      refine congrArg (fst _ _ ≫ ·) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [moduleFamilyProj, Category.assoc, lift_fst, ha]
        simp [MarkedPair.baseAt]
      · rw [moduleFamilyProj, Category.assoc, lift_snd, hn]
        simp [MarkedPair.baseAt]) fun a _ => hc a
  let v : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  refine ⟨l.app _ v, (sectionMap_eq_qcohFamily _).trans ?_⟩
  have hv : (SSet.const (l.app _ v) : (dgPoints W : SSet.{u + 1}) ⟶ _) = SSet.const v ≫ l := by
    ext d z
    exact (NatTrans.naturality_apply l _ v).symm
  refine (congrArg (fun c => lift (𝟙 _) c ≫ qcohFamily W) hv).trans ?_
  rw [← lift_whiskerLeft_assoc, hf, lift_fst_assoc, Category.id_comp]

/-- The transformation of a homotopy, with the parameter first. -/
def parameterFamily (h : Y.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) :
    (Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y :=
  lift (snd _ _) (fst _ _) ≫ pullbackHomotopy h hh

/-- Its modules are those at the values of the homotopy. -/
theorem whiskerLeft_parameterFamily (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) :
    (dgPoints Y : SSet.{u + 1}) ◁ parameterFamily h hh ≫ qcohFamily Y =
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ snd _ _) ≫
        qcohFamily Y := by
  rw [parameterFamily, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_pullbackHomotopy,
    ← Category.assoc]
  congr 1

/-- A homotopy of the identity to itself is the identity at both ends. -/
theorem lift_const_parameterFamily (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (ht : lift (𝟙 _) (SSet.const t) ≫ h = Hom.points (𝟙 Y)) :
    lift (SSet.const t) (𝟙 (QCoh Y : SSet.{u + 1})) ≫ parameterFamily h hh = 𝟙 _ := by
  rw [parameterFamily, comp_lift_assoc, lift_snd, lift_fst,
    lift_const_pullbackHomotopy (𝟙 Y) _ hh _ ht, underlyingPullback_id]

/-- **Compatible homotopies give compatible endomorphisms.** -/
theorem parameterFamily_pullback (g : W ⟶ Y) {h' : W.points ⊗ Δ[1] ⟶ W.points}
    (hh' : h' ≫ W.proj = fst _ _ ≫ W.proj) {h : Y.points ⊗ Δ[1] ⟶ Y.points}
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) (e : h' ≫ Hom.points g = Hom.points g ▷ Δ[1] ≫ h) :
    (Δ[1] : SSet.{u + 1}) ◁ underlyingPullback g ≫ parameterFamily h' hh' =
      parameterFamily h hh ≫ underlyingPullback g := by
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_parameterFamily,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_underlyingPullback,
    whisker_exchange_assoc, whiskerLeft_parameterFamily]
  have h₁ : (dgPoints W : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ underlyingPullback g) ≫
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ dgPointsHomotopy h' hh') (snd _ _ ≫ snd _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ dgPointsHomotopy h' hh') (snd _ _ ≫ snd _ _) ≫
        (dgPoints W : SSet.{u + 1}) ◁ underlyingPullback g := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [comp_lift_assoc]
  rw [reassoc_of% h₁, whiskerLeft_underlyingPullback, lift_whiskerRight_assoc, Category.assoc,
    dgPointsHomotopy_comp_dgPointsMap g hh' hh e, lift_whiskerRight_assoc, ← Category.assoc
      (dgPointsMap g ▷ _), comp_lift, comp_lift_assoc]
  simp

/-- **At a twisted sheaf whose signs the homotopy changes by the crossing it is negation**, when the
homotopy fixes the modules before the twist. -/
theorem parameterFamily_eq_negFamily (h : W.points ⊗ Δ[1] ⟶ W.points)
    (hh : h ≫ W.proj = fst _ _ ≫ W.proj) {s : (dgPoints W : SSet.{u + 1}) ⟶ moduleFamily k}
    (hν : dgPointsHomotopy h hh ≫ s = fst _ _ ≫ s)
    (ha : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
    (ε : (dgPoints W : SSet.{u + 1}) ⟶ nerve Signs.{u})
    (hε : ∀ {d : SimplexCategoryᵒᵖ} (z : (dgPoints W : SSet.{u + 1}).obj d)
      (t : (Δ[1] : SSet.{u + 1}).obj d) (i j : ULift.{u} (Fin (d.unop.len + 1))) (hij : i ≤ j),
      signOf (signsAt ε ((dgPointsHomotopy h hh).app d (z, t))) hij =
        signOf (signsAt ε z) hij * signOf (signsAt crossingSigns t) hij)
    (G : (QCoh W : SSet.{u + 1}) _⦋0⦌)
    (hG : sectionMap W G = twist s ha ε) :
    lift (𝟙 Δ[1]) (SSet.const G) ≫ parameterFamily h hh =
      lift (𝟙 Δ[1]) (SSet.const G) ≫ negFamily W := by
  let ν := dgPointsHomotopy h hh
  have hf : (fst (dgPoints W : SSet.{u + 1}) Δ[1] ≫ s) ≫ moduleFamilyToNFin k =
      SSet.const (NFin.pt.{u + 1} 1) := by rw [Category.assoc, ha, SSet.comp_const]
  have hνf : (ν ≫ s) ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := hν ▸ hf
  have hl : (dgPoints W : SSet.{u + 1}) ◁ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const G) ≫
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ ν) (snd _ _ ≫ snd _ _) ≫ qcohFamily W =
      ν ≫ sectionMap W G := by
    rw [sectionMap_eq_qcohFamily, ← Category.assoc, ← Category.assoc ν]
    congr 1
  have hr : (dgPoints W : SSet.{u + 1}) ◁ lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const G) ≫
      (dgPoints W : SSet.{u + 1}) ◁ snd _ _ ≫ qcohFamily W = fst _ _ ≫ sectionMap W G := by
    rw [sectionMap_eq_qcohFamily, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd,
      comp_lift_assoc, Category.comp_id, SSet.comp_const]
    congr 1
  refine qcoh_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_parameterFamily,
    MonoidalCategory.whiskerLeft_comp_assoc, SignTwist.whiskerLeft_negFamily,
    SignTwist.negModules]
  rw [← SignTwist.comp_twist _ _ _ _ (by
    rw [Category.assoc, SignTwist.nfin_crossing_qcohFamily, SSet.comp_const])]
  refine hl.trans ?_
  rw [hG]
  refine ((SignTwist.comp_twist _ _ _ _ hνf).symm.trans
    (SignTwist.twist_congr (hs' := hf) hν rfl)).trans ?_
  refine Eq.trans ?_ (SignTwist.twist_congr (hr.trans ((congrArg (fst _ _ ≫ ·) hG).trans
    (SignTwist.comp_twist _ _ _ _ hf).symm)) rfl (hs' := SignTwist.twist_comp_nFin _ hf _)).symm
  refine (SignTwist.twist_twist _ hf _ _ _ fun {d} z i j hij => ?_).symm
  exact hε z.1 z.2 i j hij

/-- A family over the interval gives every sheaf an endomorphism. -/
theorem exists_loop {Q : SSet.{u + 1}} (Ψ : (Δ[1] : SSet.{u + 1}) ⊗ Q ⟶ Q)
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Q) ≫ Ψ = 𝟙 Q)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Q) ≫ Ψ = 𝟙 Q) (F : Q _⦋0⦌) :
    ∃ m : Edge F F, m.edge = Ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Q.σ 0 F) := by
  have key : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Q) ≫ Ψ = 𝟙 Q →
      Ψ.app _ ((stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u + 1}) _⦋0⦌), F) = F := fun i hi =>
    (congrArg (Ψ.app _) (Prod.ext (InfinityCat.const_app_zero _ F).symm rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) F)
  refine ⟨Edge.mk (Ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Q.σ 0 F)) ?_ ?_, rfl⟩
  · refine (SSet.δ_naturality_apply Ψ 1 _).symm.trans (Eq.trans ?_ (key 0 h₀))
    exact congrArg (Ψ.app _) (Prod.ext (stdSimplex.objEquiv.injective (by
      ext (i : Fin 1); fin_cases i; rfl)) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) F))
  · refine (SSet.δ_naturality_apply Ψ 0 _).symm.trans (Eq.trans ?_ (key 1 h₁))
    exact congrArg (Ψ.app _) (Prod.ext (stdSimplex.objEquiv.injective (by
      ext (i : Fin 1); fin_cases i; rfl)) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) F))

/-- The edge of a family over the interval at a sheaf. -/
theorem lift_id_const_app {Q Q' : SSet.{u + 1}} (Ψ : (Δ[1] : SSet.{u + 1}) ⊗ Q ⟶ Q')
    (F : Q _⦋0⦌) :
    (lift (𝟙 Δ[1]) (SSet.const F) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) =
      Ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Q.σ 0 F) :=
  congrArg (Ψ.app _) (Prod.ext rfl (InfinityCat.const_app_one (A := (Δ[1] : SSet.{u + 1})) F
    (SSet.yonedaEquiv (𝟙 Δ[1]))))

/-- Two endomorphisms of all sheaves that agree at a sheaf agree at equivalent ones. -/
theorem homMk_eq_of_edge {Q : SSet.{u + 1}} [Quasicategory Q]
    (Ψ Φ : (Δ[1] : SSet.{u + 1}) ⊗ Q ⟶ Q)
    (hΨ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Q) ≫ Ψ = 𝟙 Q)
    (hΦ : ∀ i, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Q) ≫ Φ = 𝟙 Q)
    {H G : Q _⦋0⦌} (r : Edge H G) (hr : Q.IsInvertibleEdge r.edge)
    (hG : lift (𝟙 Δ[1]) (SSet.const G) ≫ Ψ = lift (𝟙 Δ[1]) (SSet.const G) ≫ Φ)
    (a b : Edge H H) (ha : a.edge = Ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Q.σ 0 H))
    (hb : b.edge = Φ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), Q.σ 0 H)) :
    homMk a.toTruncated = homMk b.toTruncated := by
  obtain ⟨ma, ma', hma, hma', hiso, hsq⟩ := exists_square_of_eq_ends Ψ (𝟙 Q) (hΨ 0) (hΨ 1) r hr
  obtain ⟨mb, mb', hmb, hmb', -, hsq'⟩ := exists_square_of_eq_ends Φ (𝟙 Q) (hΦ 0) (hΦ 1) r hr
  obtain rfl : ma = a := Edge.ext (hma.trans ((lift_id_const_app Ψ H).trans ha.symm))
  obtain rfl : mb = b := Edge.ext (hmb.trans ((lift_id_const_app Φ H).trans hb.symm))
  obtain rfl : ma' = mb' := Edge.ext (hma'.trans
    ((congrArg (fun m => m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))) hG).trans hmb'.symm))
  exact (cancel_mono (homMk (r.map (𝟙 Q)).toTruncated)).1 (hsq.trans hsq'.symm)

/-- The loop of a homotopy at a dg point. -/
abbrev homotopyLoop (h : Y.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : (dgPoints Y : SSet.{u + 1}) _⦋1⦌ :=
  (dgPointsHomotopy h hh).app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y, SSet.yonedaEquiv (𝟙 Δ[1]))

/-- Where the two endomorphisms of a sheaf are homotopic the loop acts by negation. -/
theorem isNegationEdge_of_compStruct (h : Y.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {a b : Edge F F}
    (c : Edge.CompStruct a (Edge.id F) b)
    (ha : a.edge = (parameterFamily h hh).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F))
    (hb : b.edge = (negFamily Y).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsNegationEdge ((dgPoints.algebra Y).app _ y) ((sectionMap Y F).app _ y)
      ((sectionMap Y F).app _ (homotopyLoop h hh y)) := by
  let D : SSet.{u + 1} := dgPoints Y
  let w : D _⦋2⦌ := D.σ 1 (D.σ 0 y)
  have hw₀ : D.δ 0 w = D.σ 0 y := by
    refine (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    exact congrArg (D.σ 0) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) y)
  have hw₁ : D.δ 1 w = D.σ 0 y := SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _
  have hw₂ : D.δ 2 w = D.σ 0 y := SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _
  let φ := qcohFamily Y
  have hf : ∀ i : Fin 3, (moduleFamily k).δ i (φ.app _ (w, c.simplex)) =
      φ.app _ (D.δ i w, (QCoh Y : SSet.{u + 1}).δ i c.simplex) := fun i =>
    SSet.δ_naturality_apply φ i (w, c.simplex) |>.symm
  have hval : ∀ (z : D _⦋1⦌), φ.app _ (z, (QCoh Y : SSet.{u + 1}).σ 0 F) =
      (sectionMap Y F).app _ z := fun z => by
    rw [sectionMap_eq_qcohFamily, NatTrans.comp_app_apply]
    exact congrArg (φ.app _) (Prod.ext rfl (InfinityCat.const_app_one F z).symm)
  have hval₀ : φ.app _ (y, F) = (sectionMap Y F).app _ y := by
    rw [sectionMap_eq_qcohFamily, NatTrans.comp_app_apply]
    exact congrArg (φ.app _) (Prod.ext rfl (InfinityCat.const_app_zero F y).symm)
  refine ⟨φ.app _ (w, c.simplex), ?_, ?_, ?_, ?_⟩
  · refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const ⦋2⦌ ⦋0⦌ 0, ?_⟩
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
      (qcohFamily_comp_proj Y =≫ fst _ _) (op ⦋2⦌))
      ((w, c.simplex) : (D ⊗ (QCoh Y : SSet.{u + 1})).obj (op ⦋2⦌))
    refine Eq.trans ?_ hp.symm
    change _ = (dgPoints.algebra Y).app _ w
    rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    change (DGAlgebra k).map _ _ =
      (DGAlgebra k).map (SimplexCategory.σ 1).op ((DGAlgebra k).map (SimplexCategory.σ 0).op _)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun m : ⦋2⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map m.op _) (Subsingleton.elim _ _)
  · rw [hf, c.d₂, hw₂, ha]
    refine Eq.trans ?_ (hval _)
    let x : (D ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}))).obj (op ⦋1⦌) :=
      (D.σ 0 y, (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F))
    have e : φ.app _ ((D ◁ parameterFamily h hh).app _ x) =
        (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ dgPointsHomotopy h hh) (snd _ _ ≫ snd _ _) ≫
          qcohFamily Y).app _ x := by
      rw [← NatTrans.comp_app_apply, ← whiskerLeft_parameterFamily h hh]
    refine Eq.trans e ?_
    rw [NatTrans.comp_app_apply]
    rfl
  · rw [hf, c.d₁, hw₁, hb, ← hval₀]
    exact SignTwist.qcohFamily_negFamily Y F y
  · rw [hf, c.d₀, hw₀, Edge.id_edge, hval, SSet.σ_naturality_apply]

/-- **Negation descends along an equivalence of sheaves.** -/
theorem exists_negated_preimage (g : W ⟶ Y)
    (hg : InfinityCat.IsEquivalence (underlyingPullback g))
    {h' : W.points ⊗ Δ[1] ⟶ W.points} (hh' : h' ≫ W.proj = fst _ _ ≫ W.proj)
    {h : Y.points ⊗ Δ[1] ⟶ Y.points} (hh : h ≫ Y.proj = fst _ _ ≫ Y.proj)
    (e : h' ≫ Hom.points g = Hom.points g ▷ Δ[1] ≫ h)
    (hW : ∀ i, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h' = Hom.points (𝟙 W))
    (hY : ∀ i, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h = Hom.points (𝟙 Y))
    (G : (QCoh W : SSet.{u + 1}) _⦋0⦌)
    (hG : lift (𝟙 Δ[1]) (SSet.const G) ≫ parameterFamily h' hh' =
      lift (𝟙 Δ[1]) (SSet.const G) ≫ negFamily W) :
    ∃ (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (r : Edge ((underlyingPullback g).app _ F) G),
      (QCoh W : SSet.{u + 1}).IsInvertibleEdge r.edge ∧
      ∀ y, IsNegationEdge ((dgPoints.algebra Y).app _ y) ((sectionMap Y F).app _ y)
        ((sectionMap Y F).app _ (homotopyLoop h hh y)) := by
  obtain ⟨qY, qW, -⟩ := id hg
  have := InfinityCat.isEquivalence_hoFunctor_map hg
  let U := (hoFunctor.map (underlyingPullback g)).toFunctor
  obtain ⟨F, hF⟩ : ∃ F, Nonempty (U.obj (hoObj F) ≅ hoObj G) := by
    obtain ⟨⟨F⟩⟩ := (⟨U.objPreimage (hoObj G)⟩ : Nonempty _)
    exact ⟨_, ⟨U.objObjPreimageIso (hoObj G)⟩⟩
  obtain ⟨i⟩ := hF
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (x := (underlyingPullback g).app _ F) (y := G) i.hom
  have hri : (QCoh W : SSet.{u + 1}).IsInvertibleEdge r.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hr]
    exact i.isIso_hom
  refine ⟨F, r, hri, ?_⟩
  have endY : ∀ j, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (QCoh Y : SSet.{u + 1})) ≫
      parameterFamily h hh = 𝟙 _ := fun j => lift_const_parameterFamily h hh _ (hY j)
  have endW : ∀ j, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (QCoh W : SSet.{u + 1})) ≫
      parameterFamily h' hh' = 𝟙 _ := fun j => lift_const_parameterFamily h' hh' _ (hW j)
  obtain ⟨a, ha⟩ := exists_loop (parameterFamily h hh) (endY 0) (endY 1) F
  obtain ⟨b, hb⟩ := exists_loop (negFamily Y) (SignTwist.lift_const_negFamily Y _)
    (SignTwist.lift_const_negFamily Y _) F
  have push : ∀ {Φ : (Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y}
      {Φ' : (Δ[1] : SSet.{u + 1}) ⊗ (QCoh W : SSet.{u + 1}) ⟶ QCoh W},
      (Δ[1] : SSet.{u + 1}) ◁ underlyingPullback g ≫ Φ' = Φ ≫ underlyingPullback g →
      ∀ m : Edge F F, m.edge = Φ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F) →
      (m.map (underlyingPullback g)).edge = Φ'.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
        (QCoh W : SSet.{u + 1}).σ 0 ((underlyingPullback g).app _ F)) := by
    intro Φ Φ' hΦ m hm
    let x : ((Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})).obj (op ⦋1⦌) :=
      (SSet.yonedaEquiv (𝟙 Δ[1]), (QCoh Y : SSet.{u + 1}).σ 0 F)
    have hx : Φ'.app _ (((Δ[1] : SSet.{u + 1}) ◁ underlyingPullback g).app _ x) =
        (underlyingPullback g).app _ (Φ.app _ x) := by
      rw [← NatTrans.comp_app_apply, hΦ, NatTrans.comp_app_apply]
    rw [Edge.map_edge, hm]
    refine hx.symm.trans ?_
    exact congrArg (fun z => Φ'.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), z))
      (SSet.σ_naturality_apply (underlyingPullback g) (0 : Fin 1) F)
  have key := homMk_eq_of_edge (parameterFamily h' hh') (negFamily W) endW
    (fun j => SignTwist.lift_const_negFamily W _) r hri hG _ _
    (push (parameterFamily_pullback g hh' hh e) a ha) (push (SignTwist.negFamily_pullback Y g) b hb)
  have hab : homMk a.toTruncated = homMk b.toTruncated :=
    U.map_injective (show U.map (homMk a.toTruncated) = U.map (homMk b.toTruncated) from key)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff a (Edge.id F) b).2
    ((congrArg (homMk a.toTruncated ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans hab))
  exact isNegationEdge_of_compStruct h hh c ha hb

end LanglandsTheory

end
