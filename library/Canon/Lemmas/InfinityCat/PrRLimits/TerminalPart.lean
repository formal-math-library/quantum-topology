import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromColimit
import Canon.Lemmas.InfinityCat.PrRLimits.ArrowNaturality

/-!
# The terminal arrows out of the values of a functor

The terminal arrows span a full part of the arrows out of values of `f : C ⟶ D`.  When every
object of `D` has one, it projects to `D` by a trivial fibration and to `C` by an isofibration:
it is a model of the right adjoint of `f` that is an isofibration, so pullbacks along it are
strict pullbacks.

## Main definitions and results

* `InfinityCat.terminalVertices`, `InfinityCat.terminalPart`.
* `InfinityCat.hasLiftingProperty_terminalPart_π`: the trivial fibration to `D`.
* `InfinityCat.isIsofibration_terminalPart_base`: the isofibration to `C`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The vertices of `arrowsFrom f` whose arrow is terminal. -/
def terminalVertices (f : C ⟶ D) : Set ((arrowsFrom f) _⦋0⦌) :=
  {z | IsTerminalArrow f ((arrowsFrom.base f).app _ z) (vertexArrow z)}

/-- The full part of `arrowsFrom f` on the terminal arrows. -/
noncomputable abbrev terminalPart (f : C ⟶ D) : (arrowsFrom f).Subcomplex :=
  fullSubcomplex (arrowsFrom f) (terminalVertices f)

/-- The terminal arrows lie over their targets by a trivial fibration. -/
theorem hasLiftingProperty_terminalPart_π [Quasicategory D] {f : C ⟶ D}
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)
    (n : ℕ) : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((terminalPart f).ι ≫ arrowsFrom.π f) := by
  refine ⟨fun {σ τ} sq => ?_⟩
  cases n with
  | zero =>
    obtain ⟨c, α, h₁, h₀, ht⟩ := hex (SSet.yonedaEquiv τ)
    have hv : arrowVertex c α h₁ ∈ terminalVertices f := by
      change IsTerminalArrow f _ _
      rwa [base_arrowVertex, vertexArrow_arrowVertex]
    let v : (terminalPart f : SSet.{u}) _⦋0⦌ :=
      ⟨arrowVertex c α h₁, (vertex_mem_fullSubcomplex_iff _).2 hv⟩
    refine ⟨⟨⟨SSet.yonedaEquiv.symm v, ?_, ?_⟩⟩⟩
    · ext
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change (arrowsFrom.π f).app _ (arrowVertex c α h₁) = _
      rw [π_app_eq, vertexArrow_arrowVertex, h₀]
  | succ n =>
    obtain ⟨l, hl, hlτ⟩ := isFinalOver_π_of_isTerminalArrow
      ((vertex_mem_fullSubcomplex_iff _).1
        (σ.app _ (boundaryVertex n (Fin.last (n + 1)))).2)
      n (σ ≫ (terminalPart f).ι) τ (by rw [Category.assoc, sq.w]) rfl
    have hrange : Subcomplex.range l ≤ terminalPart f := range_le_fullSubcomplex l fun y => by
      have hy : y ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
        simp [boundary_obj_eq_univ]
      have e : l.app _ y = (σ.app _ ⟨y, hy⟩).1 :=
        congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app _ ⟨y, hy⟩) hl
      exact e ▸ (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
    refine ⟨⟨⟨Subcomplex.lift l hrange, (cancel_mono (terminalPart f).ι).1 ?_, ?_⟩⟩⟩
    · rw [Category.assoc, Subcomplex.lift_ι, hl]
    · rw [Subcomplex.lift_ι_assoc, hlτ]

/-- Universality in the homotopy categories moves along an edge with invertible images at both
ends. -/
theorem IsHomUniversal.of_edge [Quasicategory D] {f : C ⟶ D} {z z' : (arrowsFrom f) _⦋0⦌}
    (g : Edge z z') (h : IsHomUniversal f (arrowsFromEdge z))
    [IsIso (HomotopyCategory.homMk (g.map (arrowsFrom.base f)).toTruncated)]
    [IsIso (HomotopyCategory.homMk (g.map (arrowsFrom.π f)).toTruncated)] :
    IsHomUniversal f (arrowsFromEdge z') := fun x => by
  let u := HomotopyCategory.homMk (g.map (arrowsFrom.base f)).toTruncated
  let v := HomotopyCategory.homMk (g.map (arrowsFrom.π f)).toTruncated
  have hu : Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ _ =>
      k ≫ inv u := (Iso.homToEquiv (asIso u).symm).bijective
  have hv : Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj D)
      (f.app _ x) ⟶ _ => k ≫ v := (Iso.homToEquiv (asIso v)).bijective
  refine Eq.mpr (congrArg Function.Bijective (funext fun k => ?_)) (hv.comp ((h x).comp hu))
  let F := SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)
  have e : F.map u ≫ HomotopyCategory.homMk (arrowsFromEdge z').toTruncated =
      HomotopyCategory.homMk (arrowsFromEdge z).toTruncated ≫ v := homMk_map_base_comp_arrowsFromEdge g
  calc F.map k ≫ HomotopyCategory.homMk (arrowsFromEdge z').toTruncated
      = F.map ((k ≫ inv u) ≫ u) ≫ HomotopyCategory.homMk (arrowsFromEdge z').toTruncated := by
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = (F.map (k ≫ inv u) ≫ F.map u) ≫ HomotopyCategory.homMk (arrowsFromEdge z').toTruncated :=
        congrArg (· ≫ _) (F.map_comp _ _)
    _ = F.map (k ≫ inv u) ≫ (F.map u ≫ HomotopyCategory.homMk (arrowsFromEdge z').toTruncated) :=
        Category.assoc _ _ _
    _ = F.map (k ≫ inv u) ≫ (HomotopyCategory.homMk (arrowsFromEdge z).toTruncated ≫ v) :=
        congrArg (_ ≫ ·) e
    _ = _ := (Category.assoc _ _ _).symm

/-- An invertible edge out of a terminal arrow ends at a terminal arrow. -/
theorem mem_terminalVertices_of_invStruct [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)
    {z z' : (arrowsFrom f) _⦋0⦌} (g : Edge z z') (hg : g.InvStruct) (hz : z ∈ terminalVertices f) :
    z' ∈ terminalVertices f := by
  have hu : IsHomUniversal f (arrowsFromEdge z) := by
    refine IsTerminalArrow.isHomUniversal hex _ ?_
    rw [arrowsFromEdge_edge]
    exact hz
  have := isIso_homMk_of_invStruct (hg.map (arrowsFrom.base f))
  have := isIso_homMk_of_invStruct (hg.map (arrowsFrom.π f))
  obtain ⟨c₀, α₀, h₁, h₀, ht⟩ := hex ((arrowsFrom.π f).app _ z')
  change IsTerminalArrow f _ _
  rw [← arrowsFromEdge_edge]
  exact (IsHomUniversal.of_edge g hu).isTerminalArrow (α₀ := Edge.mk α₀ h₁ h₀)
    (IsTerminalArrow.isHomUniversal hex _ ht) ht

/-- Evaluation of the arrows out of values at their objects is an isofibration. -/
theorem isIsofibration_base [Quasicategory C] [Quasicategory D] (f : C ⟶ D) :
    IsIsofibration (arrowsFrom.base f) :=
  (isIsofibration_arrowEnd_zero D).of_isPullback (IsPullback.of_hasPullback f (arrowEnd D 0)).flip

/-- **The terminal arrows lie over their objects by an isofibration.** -/
theorem isIsofibration_terminalPart_base [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α) :
    IsIsofibration ((terminalPart f).ι ≫ arrowsFrom.base f) := by
  obtain ⟨hA, -, hi, hlift⟩ := isIsofibration_base f
  refine ⟨inferInstance, inferInstance,
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hi.mem⟩,
    fun x y e he => ?_⟩
  obtain ⟨z, g, ⟨I⟩, hge⟩ := hlift x.1 y e he
  have hx : x.1 ∈ terminalVertices f := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hz : z ∈ terminalVertices f := mem_terminalVertices_of_invStruct hex g I hx
  have hmem := mem_fullSubcomplex_of_edge g hx hz
  refine ⟨⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩, Edge.mk ⟨g.edge, hmem⟩
    (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq), ?_, hge⟩
  exact IsInvertibleEdge.nonempty_invStruct (isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (X := (terminalPart f : SSet.{u})) ⟨g.edge, hmem⟩) rfl (isInvertibleEdge_fullSubcomplex (P := terminalVertices f) ⟨g.edge, hmem⟩
      (isInvertibleEdge_of_edge_eq (f := g) rfl (isInvertibleEdge_of_invStruct I))))

end InfinityCat
