import Canon.Lemmas.HigherCat.FibrewiseComparison
import Canon.Lemmas.HigherCat.SquareLoopsBasePoint
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Connected relative fibres from a split class

Let a diagram have a least vertex `m` and an edge from it to a vertex `v` whose class has a
section.  When the points over the start transported to one component at the end are in one
component, the maps over the diagram with a given value at `v` form a connected nonempty space.

## Main results

* `LanglandsSpectral.subsingleton_π₀_fibre_of_full`
* `LanglandsSpectral.nonempty_fibre_of_surjective`
* `LanglandsSpectral.connected_relFibre_of_split`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section Fibration

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (w : Δ[0] ⟶ B)

omit [Fibration p] in
/-- A point of the fibre over a given point. -/
theorem exists_fibre_point_of_eq (y : E _⦋0⦌) (h : p.app _ y = SSet.yonedaEquiv w) :
    ∃ z : (pullback p w) _⦋0⦌, (pullback.fst p w).app _ z = y :=
  ⟨SSet.yonedaEquiv (pullback.lift (SSet.const y) (𝟙 _) (by
      rw [Category.id_comp, SSet.const_comp, h, const_yonedaEquiv])),
    by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]⟩

/-- A fibration surjective on components has nonempty fibres. -/
theorem nonempty_fibre_of_surjective [SSet.KanComplex B]
    (hp : Function.Surjective (SSet.mapπ₀ p)) : Nonempty ((pullback p w) _⦋0⦌) := by
  obtain ⟨s, hs⟩ := hp (SSet.π₀.mk (SSet.yonedaEquiv w))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq B hs
  obtain ⟨a, -, hpa⟩ := FusionFieldTheory.exists_edge_lift p d.edge y d.src_eq.symm
  obtain ⟨z, -⟩ := exists_fibre_point_of_eq p w (E.δ 0 a)
    (by rw [SSet.δ_naturality_apply, hpa, d.tgt_eq])
  exact ⟨z⟩

/-- **A fibration injective on components and full on loops has connected fibres.** -/
theorem subsingleton_π₀_fibre_of_full [SSet.KanComplex E] [SSet.KanComplex B] [(hoMap p).Full]
    (hp : Function.Injective (SSet.mapπ₀ p)) : Subsingleton (SSet.π₀ (pullback p w)) := by
  refine ⟨fun s s' => ?_⟩
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective s'
  have hz : ∀ y : (pullback p w) _⦋0⦌, p.app _ ((pullback.fst p w).app _ y) =
      SSet.yonedaEquiv w := fun y =>
    (congrArg (fun f => f.app (op ⦋0⦌) y) (pullback.condition (f := p) (g := w))).trans
      (congrArg (fun t => w.app _ t) (eq_of_point _ _))
  let x := (pullback.fst p w).app _ z
  let x' := (pullback.fst p w).app _ z'
  obtain ⟨d₀⟩ := nonempty_edge_of_π₀_mk_eq E (x := x) (y := x') (hp (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hz, hz]))
  -- correct the edge by a loop
  have hx : p.app _ x = p.app _ x' := (hz z).trans (hz z').symm
  let one : (hoMap p).obj (hoVertex x') ⟶ (hoMap p).obj (hoVertex x) :=
    eqToHom (congrArg hoVertex hx.symm)
  obtain ⟨(γ : hoVertex x ⟶ hoVertex x), hγ⟩ :=
    (hoMap p).map_surjective ((hoMap p).map (edgeHom d₀) ≫ one)
  have := isIso_of_kanComplex γ
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (inv γ ≫ edgeHom d₀)
  have := isIso_of_kanComplex ((hoMap p).map (edgeHom d₀))
  have key : edgeHom (d.map p) ≫ one = 𝟙 _ := by
    have h : edgeHom d = inv γ ≫ edgeHom d₀ := hd
    exact (congrArg (· ≫ one) ((congrArg (hoMap p).map h).trans
        ((hoMap p).map_comp _ _))).trans ((Category.assoc _ _ _).trans
      ((congrArg ((hoMap p).map (inv γ) ≫ ·) hγ.symm).trans (((hoMap p).map_comp _ _).symm.trans
        ((congrArg (hoMap p).map (IsIso.inv_hom_id γ)).trans ((hoMap p).map_id _)))))
  -- move it into the fibre
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff (SSet.Edge.id (p.app _ x))
    (SSet.Edge.id (p.app _ x)) ((d.map p).ofEq rfl hx.symm)).2 (by
      have h₁ := edgeHom_eq_id (SSet.Edge.id (p.app _ x)) (SSet.Edge.id_edge _)
      exact ((congrArg₂ (· ≫ ·) h₁ h₁).trans (Category.id_comp _)).trans
        ((edgeHom_comp_eqToHom (d.map p) hx.symm _).symm.trans key).symm)
  obtain ⟨t, ht₂, ht₁, ht⟩ := (leftFibrations_of_fibration p).exists_triangle
    (SSet.Edge.id x).edge d.edge σ.simplex ((SSet.Edge.id x).src_eq.trans d.src_eq.symm)
    (σ.d₂.trans (by rw [SSet.Edge.id_edge, SSet.Edge.id_edge, SSet.σ_naturality_apply]))
    σ.d₁
  let δ : SSet.Edge x x' := SSet.Edge.mk (E.δ 0 t)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
      ((congrArg (E.δ 0) ht₂).trans (SSet.Edge.id x).tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
      ((congrArg (E.δ 0) ht₁).trans d.tgt_eq))
  have hδ : p.app _ δ.edge = B.σ 0 (p.app _ x) :=
    (SSet.δ_naturality_apply p 0 t).trans
      ((congrArg (B.δ 0) ht).trans (σ.d₀.trans (SSet.Edge.id_edge _)))
  let D : Δ[1] ⟶ pullback p w := pullback.lift (SSet.yonedaEquiv.symm δ.edge)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [SSet.yonedaEquiv_symm_comp, hδ, FusionFieldTheory.yonedaEquiv_symm_σ, hz,
        ← SSet.comp_const (X := Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _),
        const_yonedaEquiv])
  have hD : (pullback.fst p w).app _ (SSet.yonedaEquiv D) = δ.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hinj : ∀ y y' : (pullback p w) _⦋0⦌,
      (pullback.fst p w).app _ y = (pullback.fst p w).app _ y' → y = y' := fun y y' hy => by
    apply SSet.yonedaEquiv.symm.injective
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hy]
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv D)
    (hinj _ _ (by rw [SSet.δ_naturality_apply, hD, δ.src_eq]))
    (hinj _ _ (by rw [SSet.δ_naturality_apply, hD, δ.tgt_eq])))

end Fibration

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B}

/-- Transporting along a composite: injectivity composes. -/
theorem injective_transports_comp (hW : leftFibrations W.hom) {u v w : B _⦋0⦌}
    {a : hoObj u ⟶ hoObj v} {b : hoObj v ⟶ hoObj w}
    (ha : ∀ x x' y, Transports (W := W) a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x')
    (hb : ∀ x x' y, Transports (W := W) b x y → Transports b x' y → SSet.π₀.mk x = SSet.π₀.mk x') :
    ∀ x x' y, Transports (W := W) (a ≫ b) x y → Transports (a ≫ b) x' y →
      SSet.π₀.mk x = SSet.π₀.mk x' := by
  intro x x' y h h'
  obtain ⟨z, hz⟩ := Transports.exists_right hW a x
  obtain ⟨z', hz'⟩ := Transports.exists_right hW a x'
  exact ha x x' z' (hz.congr hW rfl (hb z z' y (hz.div' hW h rfl) (hz'.div' hW h' rfl))) hz'

/-- Transporting along an invertible class is injective. -/
theorem injective_transports_of_isIso (hW : leftFibrations W.hom) {u v : B _⦋0⦌}
    (a : hoObj u ⟶ hoObj v) [IsIso a] :
    ∀ x x' y, Transports (W := W) a x y → Transports a x' y → SSet.π₀.mk x = SSet.π₀.mk x' :=
  fun _ _ _ h h' => (h.inv hW (IsIso.hom_inv_id a)).π₀_mk_eq hW (h'.inv hW (IsIso.hom_inv_id a))

/-- **Relative fibres at the end of a split class are connected and nonempty.** -/
theorem connected_relFibre_of_split (hW : leftFibrations W.hom) {K : SSet.{u}} (p : K ⟶ B)
    {m v : K _⦋0⦌} (e : SSet.Edge m v)
    (hm : SSet.leftAnodyne (SSet.const m : (Δ[0] : SSet.{u}) ⟶ K))
    {b₀ b : B _⦋0⦌} (h₀ : p.app _ m = b₀) (hv : p.app _ v = b) {a : hoObj b₀ ⟶ hoObj b}
    (ha : edgeClass (diagramEdge p e h₀ hv) = a) {s : hoObj b ⟶ hoObj b₀} (hs : s ≫ a = 𝟙 _)
    (hinj : ∀ x x' y, Transports (W := W) a x y → Transports a x' y →
      SSet.π₀.mk x = SSet.π₀.mk x')
    (x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b)) :
    Subsingleton (SSet.π₀ (relFibre hv W x)) ∧ Nonempty ((relFibre hv W x) _⦋0⦌) := by
  have := hW.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b₀
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have := mapOver.fibration_evalTo hW hv
  have hw := mapOver.isWeakEquivalence_evalTo hW h₀ hm
  have htr : ∀ z, Transports a ((mapOver.evalTo W.hom h₀).app _ z)
      ((mapOver.evalTo W.hom hv).app _ z) := fun z => ha ▸ transports_evalTo p e h₀ hv z
  obtain ⟨Φ, hΦ⟩ := exists_isTransport (W := W) hW a
  have : IsIso (s ≫ a) := by rw [hs]; infer_instance
  have := hΦ.full_of_split hW (s := s) hinj
  obtain ⟨i⟩ := (ha.symm ▸ hΦ : IsTransport (edgeClass (diagramEdge p e h₀ hv)) Φ)
    |>.nonempty_iso_diagram hW p e h₀ hv
  have := isEquivalence_hoMap hw
  have : (hoMap (mapOver.evalTo W.hom hv)).Full := Functor.Full.of_iso i
  refine ⟨subsingleton_π₀_fibre_of_full _ x fun r r' h => ?_,
    nonempty_fibre_of_surjective _ x fun r => ?_⟩
  · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective r
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective r'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine hw.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hinj _ _ _ ((htr z).congr hW rfl h) (htr z')
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective r
    obtain ⟨x₀, hx₀⟩ := Transports.exists_right hW s y
    obtain ⟨t, ht⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk x₀)
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective t
    rw [SSet.mapπ₀_mk] at ht
    refine ⟨SSet.π₀.mk z, ?_⟩
    rw [SSet.mapπ₀_mk]
    exact ((transports_id_iff hW).1
      (hs ▸ hx₀.trans hW ((htr z).congr hW ht rfl))).symm

end LanglandsSpectral

end
