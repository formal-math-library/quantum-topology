import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition

/-!
# Cones over inert partitions and coCartesian edges seen on the parts

In a symmetric monoidal infinity-category objects over the targets of an inert partition span a
limit cone with coCartesian legs, and an edge is coCartesian as soon as its composites with
coCartesian edges over the projections to the points of its target are.

## Main results

* `InfinityCat.NerveCone.exists_cone_of_partition`
* `InfinityCat.IsCoCartesianEdge.of_pi_lift`: coCartesian edges are detected along edges with
  jointly invertible associated functors.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

namespace NerveCone

variable {K : Type u} [Category.{0} K] [IsDiscrete K]

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}} [hp : IsSymmetricMonoidal p]
  {m : ℕ} {k : K → ℕ} {α : ∀ c, FinPtd.of.{u} m ⟶ FinPtd.of (k c)}

include hp in
/-- Objects over the targets of an inert partition span a limit cone with coCartesian legs. -/
theorem exists_cone_of_partition (hα : ∀ c, FinPtd.IsInert (α c))
    (hpart : ∀ j : Fin m, ∃! c, α c j ≠ none) (y : K → C _⦋0⦌)
    (hy : ∀ c, p.app _ (y c) = NFin.pt (k c)) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ C.op,
      p.app _ (opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))))) =
          NFin.pt m ∧
        (∀ c, opObjEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left c))) = y c) ∧
        (∀ c, p.app _ (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁
          (Join.edge c (0 : Fin 1))))) = (nerve.edgeMk (α c)).edge) ∧
        (∀ c, IsCoCartesianEdge p (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁
          (Join.edge c (0 : Fin 1)))))) ∧
        IsColimitOver (opFunctor.map p) F := by
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_partition hα hpart y hy
  choose e hec hep using he
  have hd : ∀ c (i : Fin 2), C.op.δ i (opObjEquiv.symm (e c).edge) =
      opObjEquiv.symm (C.δ i.rev (e c).edge) := fun c i => by
    rw [op_δ, Equiv.apply_symm_apply]
  obtain ⟨F, hF₀, hF₁⟩ := exists_of_edges (X := C.op) (x := opObjEquiv.symm x)
    (y := fun c => opObjEquiv.symm (y c)) fun c => Edge.mk (opObjEquiv.symm (e c).edge)
      ((hd c 1).trans (congrArg opObjEquiv.symm (e c).tgt_eq))
      ((hd c 0).trans (congrArg opObjEquiv.symm (e c).src_eq))
  have hleg : ∀ c, opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁
      (Join.edge c (0 : Fin 1)))) = (e c).edge := fun c => by
    rw [hF₁]
    exact opObjEquiv.apply_symm_apply _
  refine ⟨F, by rw [hF₀, Equiv.apply_symm_apply]; exact hx, fun c => ?_,
    fun c => (congrArg (p.app _) (hleg c)).trans (hep c),
    fun c => (hleg c).symm ▸ hec c, ?_⟩
  · have hv : nerveEquiv.symm (Join.left c : Join K (Fin 1)) =
        (nerve (Join K (Fin 1))).δ 1 (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) :=
      chain_ext fun i => by fin_cases i; rfl
    refine Eq.trans ?_ (opObjEquiv.apply_symm_apply (y c))
    refine congrArg opObjEquiv (((congrArg (F.app (op ⦋0⦌)) hv).trans
      (δ_naturality_apply F 1 _)).trans ?_)
    rw [hF₁]
    exact (hd c 1).trans (congrArg opObjEquiv.symm (e c).tgt_eq)
  · refine isColimitOver_opFunctor_map_of_partition hα hpart F ?_
      (fun c => (congrArg (p.app _) (hleg c)).trans (hep c)) fun c => (hleg c).symm ▸ hec c
    rw [hF₀, Equiv.apply_symm_apply]
    exact hx

end NerveCone

section Detection

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} [SSet.Quasicategory X] {p : X ⟶ nerve D}

/-- An edge over an arrow is coCartesian if its composites with coCartesian edges over arrows
with jointly invertible associated functors are coCartesian. -/
theorem IsCoCartesianEdge.of_pi_lift (hp : IsCoCartesianFibration p) {ι : Type} {a b : X _⦋0⦌}
    (e : Edge a b) {t : ι → (nerve D) _⦋0⦌} {φ : ∀ i, Edge (p.app _ b) (t i)}
    {F : ∀ i, (fibre p (p.app _ b) : SSet.{u}) ⟶ fibre p (t i)}
    (hF : ∀ i, IsAssociatedFunctor p (φ i) (F i)) (heq : IsEquivalence (Pi.lift F))
    (h : ∀ i, ∃ (c : X _⦋0⦌) (g : Edge b c) (f : Edge a c), IsCoCartesianEdge p g.edge ∧
      p.app _ g.edge = (φ i).edge ∧ Nonempty (Edge.CompStruct e g f) ∧
      IsCoCartesianEdge p f.edge) :
    IsCoCartesianEdge p e.edge := by
  obtain ⟨E, hE₁, hEp, hEc⟩ := hp.2 a (p.app _ e.edge)
    (by rw [← δ_naturality_apply, e.src_eq])
  let e₁ : Edge a (X.δ 0 E) := Edge.mk E hE₁ rfl
  have he₁ : IsCoCartesianEdge p e₁.edge := hEc
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (e₁.map p) (e.map p) hEp
  obtain ⟨s, hs, ⟨cs⟩⟩ := he₁.exists_comp_eq e _ hφ
  have key : ∀ {x y : (nerve D) _⦋0⦌} (f : Edge x y) (h : x = y),
      nerve.homEquiv f = eqToHom (congrArg nerveEquiv h) → f.edge = (nerve D).σ 0 y := by
    rintro x y f rfl hf
    exact congrArg Edge.edge (nerve.homEquiv.injective (hf.trans (nerve.homEquiv_id _).symm))
  have key' : ∀ {x y x' y' : (nerve D) _⦋0⦌} (f : Edge x y) (f' : Edge x' y') (hx : x = x')
      (hy : y = y'), f.edge = f'.edge → nerve.homEquiv f =
        eqToHom (congrArg nerveEquiv hx) ≫ nerve.homEquiv f' ≫
          eqToHom (congrArg nerveEquiv hy.symm) := by
    rintro x y _ _ f f' rfl rfl e
    rw [Edge.ext e]
    simp
  have hsp : p.app _ s.edge = (nerve D).σ 0 (p.app _ b) := key (s.map p) hy hs
  have hsi : IsIso (HomotopyCategory.homMk s.toTruncated) := by
    refine isIso_homMk_of_pi_lift hp.1 hF heq s hsp fun i => ?_
    obtain ⟨c, g, f, hg, hgp, ⟨cf⟩, hf⟩ := h i
    obtain ⟨G, hG₁, hGp, hGc⟩ := hp.2 (X.δ 0 E) (φ i).edge ((φ i).src_eq.trans hy.symm)
    let g₁ : Edge (X.δ 0 E) (X.δ 0 G) := Edge.mk G hG₁ rfl
    obtain ⟨f₁, hf₁⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk g₁.toTruncated)
    obtain ⟨cf₁⟩ := (TwoCells.nonempty_compStruct_iff e₁ g₁ f₁).2 hf₁.symm
    have hf₁c : IsCoCartesianEdge p f₁.edge := by
      have := IsCoCartesianEdge.long_of_triangle hp.1 cf₁.simplex (cf₁.d₂.symm ▸ he₁)
        (cf₁.d₀.symm ▸ hGc)
      rwa [cf₁.d₁] at this
    obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk s.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
    obtain ⟨cu⟩ := (TwoCells.nonempty_compStruct_iff s g u).2 hu.symm
    have hxc : p.app _ (X.δ 0 G) = t i := by
      rw [δ_naturality_apply, hGp, (φ i).tgt_eq]
    have hc : p.app _ c = t i := by
      rw [← g.tgt_eq, δ_naturality_apply, hgp, (φ i).tgt_eq]
    have hu' : arrowBelow p g₁ ≫ eqToHom (congrArg nerveEquiv (hxc.trans hc.symm)) =
        arrowBelow p u := by
      rw [← arrowBelow_comp cu, hs, show arrowBelow p g₁ = _ from
          key' (g₁.map p) (φ i) hy hxc hGp,
        show arrowBelow p g = _ from key' (g.map p) (φ i) rfl hc hgp]
      simp
    obtain ⟨r, hr, ⟨cr⟩⟩ := IsCoCartesianEdge.exists_comp_eq (e := g₁) hGc u _ hu'
    refine ⟨X.δ 0 G, c, g₁, g, r, hGc, hg, hGp, hgp, ?_, ?_, ?_⟩
    · exact (key (r.map p) (hxc.trans hc.symm) hr).trans (congrArg ((nerve D).σ 0) hc)
    · exact (HomotopyCategory.homMk_comp_homMk cr.toTruncated).trans hu
    · have hsq : HomotopyCategory.homMk f₁.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
          HomotopyCategory.homMk (Edge.id a).toTruncated ≫
            HomotopyCategory.homMk f.toTruncated := by
        refine Eq.trans ?_ ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
          (Category.id_comp _)).symm
        rw [hf₁, Category.assoc, HomotopyCategory.homMk_comp_homMk cr.toTruncated, hu,
          ← Category.assoc, HomotopyCategory.homMk_comp_homMk cs.toTruncated]
        exact HomotopyCategory.homMk_comp_homMk cf.toTruncated
      refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        (IsCoCartesianEdge.isInvertibleEdge_of_square hf₁c hf rfl (hc.trans hxc.symm)
          (arrowBelow_id a) hr hsq ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_))
      rw [show HomotopyCategory.homMk (Edge.id a).toTruncated = 𝟙 _ from HomotopyCategory.homMk_id _]
      infer_instance
  have := IsCoCartesianEdge.long_of_triangle hp.1 cs.simplex (cs.d₂.symm ▸ he₁)
    (cs.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp.1 s
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hsi))
  rwa [cs.d₁] at this

end Detection

end InfinityCat
