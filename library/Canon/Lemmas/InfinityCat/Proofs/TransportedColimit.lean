import Canon.Lemmas.InfinityCat.KanExtension.FixedApex
import Canon.Lemmas.InfinityCat.KanExtension.JoinCocone
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.PointwiseCone

/-!
# Colimits of a diagram and of its transport

Let a diagram `δ` in a coCartesian fibration have the transport `d` in the fibre over `s`, and let
transport out of `s` preserve the colimits of its shape.  The apices of the colimit cones on `δ`
over the cone of the transport are the colimits of `d`: a colimit relative to the fibration is a
colimit of the transported diagram (Lurie, *Higher topos theory*, Propositions 4.3.1.9 and
4.3.1.10).

## Main results

* `InfinityCat.NerveCone.exists_isColimitOver_iff_exists_isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K D : Type u} [Category.{0} K] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}
  {F : K ⥤ D} {s : D} {α : F ⟶ (Functor.const K).obj s}

/-- On the diagram of the cone of a cocone, the homotopy to the apex consists of the legs. -/
theorem whiskerLeft_toApex_coneOfCocone :
    Δ[1] ◁ nerveMap (Join.inclLeft K (Fin 1)) ≫ toApex (coneOfCocone α) = leftHomotopy α := by
  rw [whiskerLeft_comp_leftHomotopy]
  exact leftHomotopy_congr rfl (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
    heq_of_eq ((coneOfCocone α).map_id (.right 0))) fun _ ↦ HEq.rfl

variable (hp : IsCoCartesianFibration p) {δ : nerve K ⟶ X}
  {d : nerve K ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})} (hd : IsCoCartesianTransport p α δ d)
  {x : (fibre p (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌}

include hp hd

/-- The vertex of a colimit of the transport is the apex of a colimit cone. -/
theorem exists_isColimitOver_of_isCoCartesianTransport
    (hpres : ∀ {t : D} (φ : s ⟶ t)
      {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → PreservesColimitsOfShape (nerve K) G)
    {h : nerve K ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})} (h₀ : ι₀ ≫ h = d)
    (hh : IsColimitCocone h x) :
    ∃ c : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ c = δ ∧
      c ≫ p = nerveMap (coneOfCocone α) ∧ c.app _ (rightVertex K 0 0) = x.1 ∧
        IsColimitOver p c := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨T, hT, hT₀, hT₁, hTc⟩ := hd
  obtain ⟨F₁, hF₁d, hF₁x, hF₁⟩ := exists_cone h x hh.1
  have hF : IsColimitOver p (F₁ ≫ (fibre p _).ι) :=
    isColimitOver_of_isColimitCocone_fibre hp hpres (by
      rw [hF₁x]
      simpa using hF₁ (𝟙 _) (by simpa using hh))
  obtain ⟨c, hcd, hcp, hcx, hc⟩ := exists_isColimitOver_apex hp (coneOfCocone α)
    (l := lift (snd _ _) (fst _ _) ≫ T) (by
      rw [Category.assoc, hT, whiskerLeft_toApex_coneOfCocone, leftHomotopy]) (fun a ↦ by
      refine Eq.mpr (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)) (hTc a)
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]) hF
    ((Category.assoc _ _ _).trans ((congrArg (F₁ ≫ ·) (fibre_ι_comp p _)).trans (comp_const _ _)))
    (by
      rw [← Category.assoc, hF₁d, h₀]
      exact hT₁.symm)
  exact ⟨c, hcd.trans hT₀, hcp, hcx.trans (congrArg Subtype.val hF₁x), hc⟩

/-- The apex of a colimit cone is the vertex of a colimit of the transport. -/
theorem exists_isColimitCocone_of_isCoCartesianTransport {c : nerve (Join K (Fin 1)) ⟶ X}
    (hcd : nerveMap (Join.inclLeft K (Fin 1)) ≫ c = δ) (hcp : c ≫ p = nerveMap (coneOfCocone α))
    (hx : c.app _ (rightVertex K 0 0) = x.1) (hc : IsColimitOver p c) :
    ∃ h : nerve K ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u}),
      ι₀ ≫ h = d ∧ IsColimitCocone h x := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨H, hHp, hH₀, hH⟩ := hp.exists_transport_homotopy c (toApex (coneOfCocone α))
    ((atEnd_zero_leftHomotopy _).trans hcp.symm)
  have hH₁p : atEnd 1 H ≫ p = SSet.const (nerveEquiv.symm s) := by
    rw [Category.assoc, hHp]
    exact atEnd_one_toApex (coneOfCocone α)
  let F₁ : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u}) :=
    Subcomplex.lift (atEnd 1 H) (range_le_fibre p _ _ hH₁p)
  have hF₁ι : F₁ ≫ (fibre p _).ι = atEnd 1 H := Subcomplex.lift_ι _ _
  have hF₁ : IsColimitCocone (cylinder K ≫ F₁) (F₁.app _ (rightVertex K 0 0)) :=
    isColimitCocone_of_isColimitOver Limits.terminalIsTerminal (Limits.terminal.from _)
      (IsColimitOver.of_fibre p _ (hF₁ι ▸ IsColimitOver.atEnd_one_of_nerve
        ((congrArg (IsColimitOver p) hH₀).mpr hc) hH))
  -- the edge from the apex
  have he : component H (rightVertex K 0 0) ∈ (fibre p (nerveEquiv.symm s)).obj (op ⦋1⦌) := by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩
    refine Eq.symm ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    rw [Category.assoc, hHp, lift_apex_toApex]
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (nerve D).map θ.op _) (Subsingleton.elim _ _)
  let e : Edge x (F₁.app _ (rightVertex K 0 0)) :=
    Edge.mk (⟨_, he⟩ : (fibre p (nerveEquiv.symm s) : SSet.{u}) _⦋1⦌)
      (Subtype.ext ((δ_component H _ 0).trans
        ((congrArg (fun ψ ↦ ψ.app _ (rightVertex K 0 0)) hH₀).trans hx)))
      (Subtype.ext (δ_component H _ 1))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e (hH (rightVertex K 0 0))
  obtain ⟨h, hh₀, hh⟩ := hF₁.exists_of_invertible_edge I.inv
    ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  -- the diagrams
  have hd' : IsCoCartesianTransport p α δ (nerveMap (Join.inclLeft K (Fin 1)) ≫ F₁) := by
    let L : nerve K ⟶ nerve (Join K (Fin 1)) := nerveMap (Join.inclLeft K (Fin 1))
    refine ⟨lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ L ≫ H, ?_, ?_, ?_, fun k ↦ ?_⟩
    · rw [Category.assoc, Category.assoc, hHp, whiskerLeft_toApex_coneOfCocone, leftHomotopy,
        ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
    · exact (atEnd_whiskerLeft 0 L H).trans ((congrArg (L ≫ ·) hH₀).trans hcd)
    · exact (atEnd_whiskerLeft 1 L H).trans ((congrArg (L ≫ ·) hF₁ι.symm).trans
        (Category.assoc _ _ _).symm)
    · exact hH (L.app _ k)
  refine hh.exists_of_areNaturallyEquivalent_of_apex ?_
  rw [hh₀, ← Category.assoc, ι₀_cylinder]
  simpa using hd'.areNaturallyEquivalent hp (ρ := 𝟙 s) hd (fun _ ↦ (Category.comp_id _).symm)
    (G := 𝟙 _) ((nerve.edgeMk_id s).symm ▸ isAssociatedFunctor_id hp _)

/-- **The apices of the colimit cones on a diagram over the cone of a transport are the colimits of
the transport**, when transport out of the fibre over the apex preserves colimits of the shape. -/
theorem exists_isColimitOver_iff_exists_isColimitCocone
    (hpres : ∀ {t : D} (φ : s ⟶ t)
      {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → PreservesColimitsOfShape (nerve K) G) :
    (∃ c : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ c = δ ∧
        c ≫ p = nerveMap (coneOfCocone α) ∧ c.app _ (rightVertex K 0 0) = x.1 ∧
          IsColimitOver p c) ↔
      ∃ h : nerve K ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u}),
        ι₀ ≫ h = d ∧ IsColimitCocone h x :=
  ⟨fun ⟨_, hcd, hcp, hcx, hc⟩ ↦
    exists_isColimitCocone_of_isCoCartesianTransport hp hd hcd hcp hcx hc,
    fun ⟨_, h₀, hh⟩ ↦ exists_isColimitOver_of_isCoCartesianTransport hp hd hpres h₀ hh⟩

end InfinityCat.NerveCone
