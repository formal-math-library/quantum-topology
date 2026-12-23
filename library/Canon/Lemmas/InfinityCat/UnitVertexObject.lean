import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.AltSliceConservative

/-!
# Unit vertices as unit objects

A transport along the map from `{*}` to `{*, 1}` may be prescribed at one object, so in a
symmetric monoidal infinity-category every unit vertex is a unit object; and a vertex equivalent
to a unit vertex in the fibre over `{*, 1}` is one.

## Main results

* `InfinityCat.IsUnitVertex.of_isInvertibleEdge`: invariance under equivalence in the fibre.
* `InfinityCat.IsUnitVertex.of_areNaturallyEquivalentOver`: invariance under natural equivalence
  over pointed finite sets.
* `InfinityCat.IsUnitVertex.isUnitObject`: unit vertices are unit objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A vertex with an invertible edge of the fibre over `{*, 1}` from a unit vertex is a unit
vertex. -/
theorem IsUnitVertex.of_isInvertibleEdge {V : SSet.{u}} {p : V ⟶ NFin.{u}}
    (hp : InnerFibration p) {x y : (underlying p : SSet.{u}) _⦋0⦌} (h : IsUnitVertex p x.1)
    {f : Edge y x} (hf : IsInvertibleEdge f) : IsUnitVertex p y.1 := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨e, he, hc, h0⟩ := h
  have : Quasicategory (underlying p : SSet.{u}) := inferInstance
  obtain ⟨I⟩ := hf.nonempty_invStruct
  let I' : I.inv.InvStruct := ⟨f, I.invHomId, I.homInvId⟩
  let g : Edge x.1 y.1 := I.inv.map (underlying p).ι
  have hg : p.app _ g.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p (NFin.pt.{u} 1)) _)
      I.inv.edge).trans (const_app_one _ _)
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over (q := p) e g.edge
    (h0.trans g.src_eq.symm) (NFin.{u}.σ 1 (NFin.fold.{u} 0).edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he.symm)
    (by
      refine Eq.trans ?_ hg.symm
      exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le NFin.{u} (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
          (NFin.fold.{u} 0).edge).trans (congrArg (NFin.{u}.σ 0) (NFin.fold.{u} 0).tgt_eq))
  refine ⟨V.δ 1 σ, ?_, IsCoCartesianEdge.long_of_triangle hp σ (by rwa [hσ₂]) ?_, ?_⟩
  · refine (SSet.δ_naturality_apply p 1 σ).trans ((congrArg (NFin.{u}.δ 1) hσp).trans ?_)
    exact δ_comp_σ_self_apply (1 : Fin 2) _
  · rw [hσ₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp g ⟨(I'.map (underlying p).ι).ofEq rfl⟩
  · exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ V (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) σ).trans
        (((congrArg (fun a => V.δ 0 a) hσ₀).trans g.tgt_eq))

/-- A map naturally equivalent over pointed finite sets to one with a unit vertex as value has a
unit vertex as value there. -/
theorem IsUnitVertex.of_areNaturallyEquivalentOver {A V : SSet.{u}} {p : V ⟶ NFin.{u}}
    {F G : A ⟶ V} (h : AreNaturallyEquivalentOver p F G) {a : A _⦋0⦌}
    (hG : IsUnitVertex p (G.app _ a)) : IsUnitVertex p (F.app _ a) := by
  obtain ⟨hp, H, h₀, h₁, hH, hcomp⟩ := h
  obtain ⟨e, heq, he⟩ := hcomp a
  have hs : (F ≫ p).app _ a = NFin.pt.{u} 1 := by
    obtain ⟨d, hd, -, hd₀⟩ := hG
    have hFG : F ≫ p = G ≫ p := by
      rw [← h₁, Category.assoc, hH, ← Category.assoc, ι₁_fst, Category.id_comp]
    rw [hFG, NatTrans.comp_app_apply, ← hd₀, δ_naturality_apply, hd]
    exact (NFin.fold.{u} 0).tgt_eq
  revert e
  rw [hs]
  intro e heq he
  let x : (underlying p : SSet.{u}) _⦋0⦌ := (underlying p : SSet.{u}).δ 0 e
  let y : (underlying p : SSet.{u}) _⦋0⦌ := (underlying p : SSet.{u}).δ 1 e
  have hx : x.1 = G.app _ a := by
    change V.δ 0 e.1 = _
    rw [heq, ← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply, ← h₁]
    exact congrArg (H.app _) (Prod.ext (const_app_zero (X := Δ[1]) a _) rfl)
  have hy : y.1 = F.app _ a := by
    change V.δ 1 e.1 = _
    rw [heq, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, ← h₀]
    exact congrArg (H.app _) (Prod.ext (const_app_zero (X := Δ[1]) a _) rfl)
  rw [← hy]
  exact IsUnitVertex.of_isInvertibleEdge hp (x := x) (y := y) (by rwa [hx]) he

/-- A unit vertex of a symmetric monoidal infinity-category is a unit object. -/
theorem IsUnitVertex.isUnitObject {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p)
    {x : (underlying p : SSet.{u}) _⦋0⦌} (h : IsUnitVertex p x.1) :
    SymmetricMonoidalInfinityCategory.IsUnitObject ⟨V, p, hp⟩ x := by
  obtain ⟨e, he, hc, h0⟩ := h
  let K : SSet.{u} := fibre p (NFin.pt.{u} 0)
  let z : K _⦋0⦌ := ⟨V.δ 1 e, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply p 1 e).trans (by rw [he]; exact (NFin.fold.{u} 0).src_eq))⟩
  let i : (Δ[0] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm z
  have : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    exact (CategoryTheory.mono_iff_injective _).2 fun a b _ =>
      stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  let g : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ V := snd _ _ ≫ SSet.yonedaEquiv.symm e
  have hi : i = SSet.const z := SSet.yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const _).symm)
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hp.isCoCartesianFibration.exists_coCartesian_homotopy_of_mono
    i (fibre p (NFin.pt.{u} 0)).ι
    (snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.fold.{u} 0).edge) g
    (by rw [← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero, fibre_ι_comp,
      (NFin.fold.{u} 0).src_eq])
    (by rw [whiskerRight_snd_assoc, Category.assoc, yonedaEquiv_symm_comp, he])
    (by
      change ι₀ ≫ snd _ _ ≫ _ = _
      rw [← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero, hi, const_comp]
      rfl)
    (fun k => by
      change IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ snd _ _ ≫ _))
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact hc)
  have h₁ : (ι₁ ≫ G) ≫ p = SSet.const (NFin.pt.{u} 1) := by
    rw [Category.assoc, hG, ← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one,
      (NFin.fold.{u} 0).tgt_eq]
  refine ⟨Subcomplex.lift (ι₁ ≫ G) (range_le_fibre p _ _ h₁), z,
    ⟨G, ⟨hG, hGc⟩, hG₀, (Subcomplex.lift_ι _ _).symm⟩, Subtype.ext ?_⟩
  have hend : i ≫ ι₁ ≫ G = SSet.const x.1 := by
    rw [← ι₁_comp_assoc, hGi]
    change ι₁ ≫ snd _ _ ≫ _ = _
    rw [← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one, h0]
  rw [hi, const_comp] at hend
  exact ((yonedaEquiv_const _).symm.trans (congrArg SSet.yonedaEquiv hend)).trans
    (yonedaEquiv_const _)

end InfinityCat
