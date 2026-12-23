import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Transport along an edge is unique

Two coCartesian transformations over one edge of the nerve of a category, with one start, have
naturally equivalent ends in the fibre at the target of the edge.  In particular a map over the
nerve that keeps coCartesian edges commutes with associated functors up to natural equivalence.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_transport_comparison`,
  `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_transport`: uniqueness of transport.
* `InfinityCat.IsAssociatedFunctor.areNaturallyEquivalent_fibreMap`: naturality of associated
  functors.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {D : Type u} [Category.{v} D] {K X Y : SSet.{max u v}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D}

/-- Ends of coCartesian transformations over one edge with one start are joined by an
invertible transformation in the fibre at the target through which the edges correspond. -/
theorem IsCoCartesianFibration.exists_transport_comparison (hp : IsCoCartesianFibration p)
    {s t : (nerve D) _⦋0⦌} (f : Edge s t) {h h' : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) (hh' : IsCoCartesianTransformation p f.edge h')
    (h₀ : ι₀ ≫ h = ι₀ ≫ h') {g g' : K ⟶ fibre p t} (h₁ : ι₁ ≫ h = g ≫ (fibre p t).ι)
    (h₁' : ι₁ ≫ h' = g' ≫ (fibre p t).ι) : ∃ m : K ⊗ Δ[1] ⟶ fibre p t,
      ι₀ ≫ m = g ∧ ι₁ ≫ m = g' ∧ IsInvertibleTransformation m ∧
        ∀ (k : K _⦋0⦌) (a : Edge ((ι₀ ≫ h).app _ k) (g.app _ k).1)
          (a' : Edge ((ι₀ ≫ h).app _ k) (g'.app _ k).1) (d : Edge (g.app _ k).1 (g'.app _ k).1),
          a.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) →
          a'.edge = yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h') →
          d.edge = (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m)).1 →
            HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk d.toTruncated =
              HomotopyCategory.homMk a'.toTruncated := by
  have := hp.1
  have : SSet.Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨c, L, ⟨hL₀, hL', hL'', hcL⟩, c₀, c₁, cp, hc⟩ :=
    hp.exists_homotopy_between_ends h h'
    (hh'.1.trans hh.1.symm) h₀.symm hh.2 hh'.2
  have ht : (ι₁ ≫ h) ≫ p = SSet.const t := by
    rw [Category.assoc, hh.1, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  have hcp : c ≫ p = SSet.const t := by
    rw [cp, ← Category.assoc ι₁, ht, comp_const]
  let m : K ⊗ Δ[1] ⟶ fibre p t := Subcomplex.lift c (range_le_fibre p t _ hcp)
  have hmι : m ≫ (fibre p t).ι = c := Subcomplex.lift_ι _ _
  refine ⟨m, ?_, ?_, fun k => ?_, fun k a a' d ha ha' hd => ?_⟩
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hmι, c₀, h₁]
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hmι, c₁, h₁']
  · obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := p) (s := t) (hc k)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hcp _) _).trans (const_app_one t
        (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' w) (Subtype.ext (hw.trans ?_)) hwi
    change yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) =
      (fibre p t).ι.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hmι]
  · -- the square of the homotopy of homotopies, read with the given edges
    let e : Edge ((endIncl 0 K).app _ k) ((endIncl 1 K).app _ k) :=
      Edge.mk (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (β_ K Δ[1]).hom))
        (δ_one_component _ _) (δ_zero_component _ _)
    have hle : (e.map (ι₀ ≫ L)).edge = (Edge.id ((ι₀ ≫ h).app _ k)).edge := by
      change (ι₀ ≫ L).app _ e.edge = _
      rw [hL₀]
      refine Eq.trans ?_ (σ_naturality_apply (ι₀ ≫ h) 0 k)
      exact congrArg ((ι₀ ≫ h).app _)
        (const_app_one (A := (Δ[1] : SSet.{max u v})) k (SSet.yonedaEquiv (𝟙 Δ[1])))
    have hcomp : ∀ (ε : Fin 2) (v : K ⊗ Δ[1] ⟶ X), endIncl ε K ▷ Δ[1] ≫ L = v →
        (MapEdge.component L rfl rfl ((endIncl ε K).app _ k)).edge =
          yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ v) := fun ε v hv => by
      change yonedaEquiv (lift (SSet.const ((endIncl ε K).app _ k)) (𝟙 Δ[1]) ≫ L) = _
      rw [← const_comp (X := (Δ[1] : SSet.{max u v})), ← lift_whiskerRight_assoc, hv]
    have hre : (e.map (ι₁ ≫ L)).edge = d.edge := by
      rw [hd]
      change (ι₁ ≫ L).app _ e.edge =
        (fibre p t).ι.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hmι, hcL]
      rfl
    refine (HoCat.square_congr (homMk_component_square L rfl rfl e)
      ((hcomp 0 h hL').trans ha.symm) hre
      (c' := Edge.id _) (d' := a') hle ((hcomp 1 h' hL'').trans ha'.symm)).trans ?_
    exact (congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)


/-- Ends of coCartesian transformations over one edge with one start are naturally equivalent in
the fibre at the target. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_transport (hp : IsCoCartesianFibration p)
    {s t : (nerve D) _⦋0⦌} (f : Edge s t) {h h' : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) (hh' : IsCoCartesianTransformation p f.edge h')
    (h₀ : ι₀ ≫ h = ι₀ ≫ h') {g g' : K ⟶ fibre p t} (h₁ : ι₁ ≫ h = g ≫ (fibre p t).ι)
    (h₁' : ι₁ ≫ h' = g' ≫ (fibre p t).ι) : AreNaturallyEquivalent g g' :=
  let ⟨m, m₀, m₁, hm, _⟩ := hp.exists_transport_comparison f hh hh' h₀ h₁ h₁'
  ⟨m, m₀, m₁, hm⟩

/-- A map over the nerve that carries coCartesian edges to such edges commutes with associated
functors up to natural equivalence. -/
theorem IsAssociatedFunctor.areNaturallyEquivalent_fibreMap (hq : IsCoCartesianFibration q)
    (F : X ⟶ Y) (hF : F ≫ q = p)
    (hFc : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    {s t : (nerve D) _⦋0⦌} {f : Edge s t} {G : (fibre p s : SSet.{max u v}) ⟶ fibre p t}
    (hG : IsAssociatedFunctor p f G) {G' : (fibre q s : SSet.{max u v}) ⟶ fibre q t}
    (hG' : IsAssociatedFunctor q f G') :
    AreNaturallyEquivalent (fibreMap F hF s ≫ G') (G ≫ fibreMap F hF t) := by
  obtain ⟨h, ⟨hp', hc⟩, h₀, h₁⟩ := hG
  obtain ⟨h', ⟨hq', hc'⟩, h₀', h₁'⟩ := hG'
  have hFι : ∀ v, fibreMap F hF v ≫ (fibre q v).ι = (fibre p v).ι ≫ F := fun v =>
    Subcomplex.lift_ι _ _
  refine hq.areNaturallyEquivalent_transport f (h := fibreMap F hF s ▷ Δ[1] ≫ h') (h' := h ≫ F)
    ⟨by rw [Category.assoc, hq', whiskerRight_snd_assoc], fun k => ?_⟩
    ⟨by rw [Category.assoc, hF, hp'], fun k => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc' _
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hFc _ (hc k)
  · rw [ι₀_comp_assoc, h₀', hFι, ← Category.assoc ι₀, h₀]
  · rw [ι₁_comp_assoc, h₁', Category.assoc]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, hFι]

end InfinityCat
