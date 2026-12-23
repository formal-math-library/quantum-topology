/-
The loops of one fat graph of a closed surface written in those of another.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.PunctureNormal.Extension
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.DefectTQFT.AGS.MappingClassAction.LoopAction
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelDiffeo
import Canon.Lemmas.FurtherTheory.AGS.Lift
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Change of the fat graph

Two ciliated fat graphs with one vertex and the standard loops on a closed surface have the same
loops up to an automorphism of the free group that fixes the loop around the cilium.  So a
representation of the mapping class group of the surface without a disc, trivial on the
automorphisms that write a graph in itself, has canonical isomorphisms between the graphs, and
these give an action of the mapping class group of the closed surface by homeomorphisms.

Route: the standard surface is carried to the surface so that its loops go to those of either graph
(`DefectTQFT.AGS.exists_diffeomorph_marking`, from the theorem of Dehn, Nielsen and Baer), which
gives a diffeomorphism carrying the one graph to the other up to homotopy; its lift is the
automorphism.

## Main definitions

* `FurtherProofs.AlekseevSchomerus.Rewrites`: an automorphism writes one graph in another.
* `FurtherProofs.AlekseevSchomerus.topologicalGraphs`: the fat graphs of the topological surface.

## Main results

* `FurtherProofs.AlekseevSchomerus.exists_rewrites`: every graph is written in every other.
* `FurtherProofs.AlekseevSchomerus.exists_canonical_action`: the canonical isomorphisms and the
  action of the mapping classes.
-/

open Set Function FactorizationHomology
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open DefectTQFT DefectTQFT.AGS

noncomputable section

namespace FurtherProofs.AlekseevSchomerus

section

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {g : ℕ}
  {e e₁ e₂ e₃ : C(GluingPattern.Carrier.{0} (standardPattern g), S)}
  {ρ σ : MulAut (FreeGroup (Fin (2 * g)))}

/-- The automorphism `ρ` of the free group on the loops of the standard graph writes the graph `e₁`
in the graph `e₂`: it fixes the word around the cilium, and along a path between the vertices the
loop of every element `a` in `e₁` becomes that of `ρ a` in `e₂`. -/
def Rewrites (e₁ e₂ : C(GluingPattern.Carrier.{0} (standardPattern g), S))
    (ρ : MulAut (FreeGroup (Fin (2 * g)))) : Prop :=
  ρ (boundaryWord g) = boundaryWord g ∧
    ∃ γ : Path (e₁ (basePoint (standardPattern g))) (e₂ (basePoint (standardPattern g))), ∀ a,
      FundamentalGroup.Concat.map e₂ rfl (graphClassHom (standardPattern g) (ρ a)) =
        FundamentalGroup.Concat.basepointChange γ
          (FundamentalGroup.Concat.map e₁ rfl (graphClassHom (standardPattern g) a))

/-- The same in the markings of the fundamental group by the graphs. -/
theorem rewrites_iff : Rewrites e₁ e₂ ρ ↔ ρ (boundaryWord g) = boundaryWord g ∧
    ∃ γ : Path (e₁ (basePoint (standardPattern g))) (e₂ (basePoint (standardPattern g))), ∀ a,
      graphMarking e₂ (ρ a) = fundamentalGroupMulEquivOfPath γ (graphMarking e₁ a) := by
  refine and_congr_right fun _ => exists_congr fun γ => forall_congr' fun a => ?_
  rw [graphMarking_apply, graphMarking_apply, map_inv, inv_inj, ← MulOpposite.unop_inj]
  rfl

/-- The marking by the image of a graph. -/
theorem graphMarking_comp (k : C(S, T)) (a : FreeGroup (Fin (2 * g))) :
    graphMarking (k.comp e) a = FundamentalGroup.map k _ (graphMarking e a) := by
  rw [graphMarking_apply, graphMarking_apply, map_inv, inv_inj]
  generalize graphClassHom (standardPattern g) a = y
  induction y using MulOpposite.rec' with | _ y =>
  show FundamentalGroup.mapOfEq (k.comp e) rfl y =
    FundamentalGroup.map k _ (FundamentalGroup.mapOfEq e rfl y)
  rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.mapOfEq_rfl_apply]
  exact FundamentalGroup.map_comp_apply k e _ y

/-- Rewritings compose. -/
theorem Rewrites.trans (h : Rewrites e₁ e₂ ρ) (h' : Rewrites e₂ e₃ σ) :
    Rewrites e₁ e₃ (σ * ρ) := by
  obtain ⟨hρ, γ, hγ⟩ := rewrites_iff.1 h
  obtain ⟨hσ, δ, hδ⟩ := rewrites_iff.1 h'
  refine rewrites_iff.2 ⟨by rw [MulAut.mul_apply, hρ, hσ], γ.trans δ, fun a => ?_⟩
  rw [MulAut.mul_apply, hδ, hγ, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]

/-- The inverse automorphism writes the second graph in the first. -/
theorem Rewrites.symm (h : Rewrites e₁ e₂ ρ) : Rewrites e₂ e₁ ρ⁻¹ := by
  obtain ⟨hρ, γ, hγ⟩ := rewrites_iff.1 h
  refine rewrites_iff.2 ⟨(MulEquiv.symm_apply_eq ρ).2 hρ.symm, γ.symm, fun a => ?_⟩
  have h := hγ (ρ⁻¹ a)
  rw [MulAut.apply_inv_self] at h
  rw [h]
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ _).symm

/-- The images of two graphs are written in each other as the graphs are. -/
theorem Rewrites.comp (k : C(S, T)) (h : Rewrites e₁ e₂ ρ) :
    Rewrites (k.comp e₁) (k.comp e₂) ρ := by
  obtain ⟨hρ, γ, hγ⟩ := rewrites_iff.1 h
  refine rewrites_iff.2 ⟨hρ, γ.map k.continuous, fun a => ?_⟩
  rw [graphMarking_comp, graphMarking_comp, hγ]
  exact FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ _ _

/-- Homotopic graphs have the same loops. -/
theorem rewrites_of_homotopic (h : e₁.Homotopic e₂) : Rewrites e₁ e₂ 1 := by
  obtain ⟨H⟩ := h
  refine rewrites_iff.2 ⟨rfl, H.evalAt _, fun a => ?_⟩
  rw [MulAut.one_apply, graphMarking_apply, graphMarking_apply, map_inv, inv_inj]
  generalize graphClassHom (standardPattern g) a = y
  induction y using MulOpposite.rec' with | _ y =>
  show FundamentalGroup.mapOfEq e₂ rfl y =
    fundamentalGroupMulEquivOfPath _ (FundamentalGroup.mapOfEq e₁ rfl y)
  rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.mapOfEq_rfl_apply]
  exact FundamentalGroup.map_eq_mulEquivOfPath_evalAt H _ y

/-- The image of a graph under a homeomorphism is written in the graph by the lifts of the
homeomorphism. -/
theorem rewrites_comp_iff {f : S ≃ₜ S} :
    Rewrites ((f : C(S, S)).comp e) e ρ ↔ IsLiftAlong g e f ρ := by
  rw [isLift_iff_induces, rewrites_iff]
  exact and_congr_right fun _ => exists_congr fun γ => forall_congr' fun a => by
    rw [graphMarking_comp]

end

/-- An orientation-preserving diffeomorphism of a compact surface carries a fat graph to a fat
graph. -/
theorem exists_fatGraph_comp {n : ℕ} {P : GluingPattern n} {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} (f : Surface.diffeoGroup o (∅ : Set S)) (d : FatGraph P o) :
    ∃ d' : FatGraph P o, d'.toMap = ((f : S ≃ₜ S) : C(S, S)).comp d.toMap := by
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} P) :=
    IsManifold.of_le (n := ∞) (by simp)
  let Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S :=
    { (f : S ≃ₜ S).toEquiv with
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2 }
  obtain ⟨he, hd, hr, -, hp⟩ := d.isFatGraphEmbedding
  refine ⟨⟨((f : S ≃ₜ S) : C(S, S)).comp d.toMap, (f : S ≃ₜ S).isOpenEmbedding.comp he,
    fun m => IsLocalDiffeomorphAt.comp (𝓡 2) S (hd m) (Φ.isLocalDiffeomorph _),
    fun x => Manifold.Orientation.PreservesAt.comp (f := ⇑d.toMap) (g := ⇑Φ)
      (f.2.1.1.2.2 _).neg_neg (hr x)
      (Φ.mdifferentiable (by simp) _) (hd.contMDiff.mdifferentiable (by simp) _),
    isClosed_closure.isCompact, fun x hx => ?_⟩, rfl⟩
  have hrange : (range (((f : S ≃ₜ S) : C(S, S)).comp d.toMap))ᶜ =
      (f : S ≃ₜ S) '' (range d.toMap)ᶜ := by
    rw [ContinuousMap.coe_comp, range_comp]
    exact ((f : S ≃ₜ S).image_compl _).symm
  rw [hrange] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← (f : S ≃ₜ S).image_connectedComponentIn hy]
  let h := ((f : S ≃ₜ S).image (connectedComponentIn (range d.toMap)ᶜ y)).symm
  exact (hp y hy).imp (fun ⟨φ⟩ => ⟨h.trans φ⟩) fun ⟨φ⟩ => ⟨h.trans φ⟩

/-- The ciliated fat graphs with one vertex and the standard loops on the topological surface: the
images of the smooth ones under orientation-preserving homeomorphisms. -/
def topologicalGraphs {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡 2) S) (g : ℕ) :
    Set C(GluingPattern.Carrier.{0} (standardPattern g), S) :=
  {e | ∃ (f : Surface.homeoGroup o (∅ : Set S)) (d : FatGraph (standardPattern g) o),
    e = ((f : S ≃ₜ S) : C(S, S)).comp d.toMap}

/-- An automorphism of the free group on the loops that fixes the word around the cilium, as an
element of the pure mapping class group without the disc. -/
def closedElement {g : ℕ} (ρ : MulAut (FreeGroup (Fin (2 * g))))
    (h : ρ (boundaryWord g) = boundaryWord g) : pureBoundaryMod g 0 :=
  ⟨⟨ρ, h, 1, fun j => j.elim0⟩, fun j => j.elim0⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {e e₁ e₂ : C(GluingPattern.Carrier.{0} (standardPattern g), S)}

/-- The image of a graph under a homeomorphism is a graph. -/
theorem comp_mem_topologicalGraphs (f : Surface.homeoGroup o (∅ : Set S))
    (he : e ∈ topologicalGraphs o g) :
    ((f : S ≃ₜ S) : C(S, S)).comp e ∈ topologicalGraphs o g := by
  obtain ⟨h, d, rfl⟩ := he
  exact ⟨f * h, d, rfl⟩

variable [CompactSpace S]

/-- **Change of the smooth fat graph.**  Every standard fat graph of a closed surface is written in
every other. -/
theorem exists_rewrites_fatGraph (hS : Surface.IsOfType S g 0 0)
    (d₁ d₂ : FatGraph (standardPattern g) o) : ∃ ρ, Rewrites d₁.toMap d₂.toMap ρ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have := hS.connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine ⟨1, rfl, PathConnectedSpace.somePath _ _, fun a => ?_⟩
    have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
    obtain rfl : a = 1 := Subsingleton.elim _ _
    simp only [map_one]
  · obtain ⟨D₁, p₁, h₁⟩ := exists_diffeomorph_marking hg hS d₁
    obtain ⟨D₂, p₂, h₂⟩ := exists_diffeomorph_marking hg hS d₂
    let f := D₂.symm.trans D₁
    have hf : o.Preserves o f := Manifold.Orientation.Preserves.comp (f := D₁) (g := D₂.symm)
      (preserves_of_marking hg hS d₁ h₁) (preserves_of_marking hg hS d₂ h₂).diffeomorph_symm
      (D₁.mdifferentiable (by simp)) (D₂.symm.mdifferentiable (by simp))
    obtain ⟨ρ, hρ⟩ := exists_isLift hg hS d₂ ⟨f.toHomeomorph,
      Surface.mem_diffeoGroup_empty f.contMDiff f.symm.contMDiff hf⟩
    refine ⟨ρ * 1, Rewrites.trans (rewrites_iff.2 ⟨rfl, ?_⟩) (rewrites_comp_iff.2 hρ)⟩
    have hD : (f.toHomeomorph : C(S, S)).comp ⟨D₂, D₂.continuous⟩ = ⟨D₁, D₁.continuous⟩ :=
      ContinuousMap.ext fun x => congrArg D₁ (D₂.symm_apply_apply x)
    have key : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k k' : C(X, Y)}
        (hk : k = k') {x : X} {z : Y} (q : Path (k x) z) (u : FundamentalGroup X x),
        fundamentalGroupMulEquivOfPath q (FundamentalGroup.map k x u) =
          fundamentalGroupMulEquivOfPath (q.cast (congrArg (fun j => j x) hk).symm rfl)
            (FundamentalGroup.map k' x u) := by
      rintro X Y _ _ k _ rfl x z q u
      rfl
    refine ⟨p₁.symm.trans ((p₂.map f.continuous).cast
      (congrArg D₁ (D₂.symm_apply_apply _)).symm rfl), fun a => ?_⟩
    rw [MulAut.one_apply, graphMarking_comp, h₁, h₂]
    simp only [MonoidHom.comp_apply]
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ _ _).trans ?_
    refine (congrArg _ (FundamentalGroup.map_comp_apply _ _ _ _).symm).trans ?_
    refine (key hD _ _).trans (congrArg _ ?_)
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _).symm

/-- Every graph is homotopic to a smooth one. -/
theorem exists_fatGraph_homotopic (hS : Surface.IsOfType S g 0 0)
    (he : e ∈ topologicalGraphs o g) :
    ∃ d : FatGraph (standardPattern g) o, e.Homotopic d.toMap := by
  have := hS.connectedSpace
  obtain ⟨h, d, rfl⟩ := he
  obtain ⟨f, hf, hfh⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough o h.2
  obtain ⟨d', hd'⟩ := exists_fatGraph_comp ⟨f, hf⟩ d
  exact ⟨d', hd' ▸ hfh.homotopic.comp (.refl _)⟩

/-- **Change of the fat graph.**  Every graph is written in every other. -/
theorem exists_rewrites (hS : Surface.IsOfType S g 0 0) (h₁ : e₁ ∈ topologicalGraphs o g)
    (h₂ : e₂ ∈ topologicalGraphs o g) : ∃ ρ, Rewrites e₁ e₂ ρ := by
  obtain ⟨d₁, H₁⟩ := exists_fatGraph_homotopic hS h₁
  obtain ⟨d₂, H₂⟩ := exists_fatGraph_homotopic hS h₂
  obtain ⟨ρ, hρ⟩ := exists_rewrites_fatGraph hS d₁ d₂
  exact ⟨_, ((rewrites_of_homotopic H₁).trans hρ).trans (rewrites_of_homotopic H₂.symm)⟩

/-- **Canonical isomorphisms and mapping classes.**  Let the mapping class group without the disc be
represented so that the automorphisms that write a smooth graph in itself act trivially.  Then any
two graphs have one canonical element, the value of every automorphism that writes the first in the
second; these elements compose, and those from the image of a graph back to the graph represent the
mapping class group by homeomorphisms. -/
theorem exists_canonical_action (hS : Surface.IsOfType S g 0 0) {B : Type*} [Group B]
    (M : pureBoundaryMod g 0 →* B) (hM : ∀ (d : FatGraph (standardPattern g) o) (τ)
      (h : Rewrites d.toMap d.toMap τ), M (closedElement τ h.1) = 1) :
    ∃ c : C(GluingPattern.Carrier.{0} (standardPattern g), S) →
        C(GluingPattern.Carrier.{0} (standardPattern g), S) → B,
      (∀ e₁ ∈ topologicalGraphs o g, ∀ e₂ ∈ topologicalGraphs o g, ∀ ρ (h : Rewrites e₁ e₂ ρ),
        c e₁ e₂ = M (closedElement ρ h.1)) ∧
      (∀ e₁ ∈ topologicalGraphs o g, ∀ e₂ ∈ topologicalGraphs o g,
        ∀ e₃ ∈ topologicalGraphs o g, c e₁ e₃ = c e₂ e₃ * c e₁ e₂) ∧
      ∀ e ∈ topologicalGraphs o g, ∃ α : Surface.HomeoMod o (∅ : Set S) →* B,
        ∀ f : Surface.homeoGroup o (∅ : Set S),
          α (QuotientGroup.mk f) = c (((f : S ≃ₜ S) : C(S, S)).comp e) e := by
  classical
  let c : C(GluingPattern.Carrier.{0} (standardPattern g), S) →
      C(GluingPattern.Carrier.{0} (standardPattern g), S) → B := fun e₁ e₂ =>
    if h : ∃ ρ, Rewrites e₁ e₂ ρ then M (closedElement h.choose h.choose_spec.1) else 1
  -- automorphisms that write a graph in itself act trivially
  have hself : ∀ e ∈ topologicalGraphs o g, ∀ τ (h : Rewrites e e τ),
      M (closedElement τ h.1) = 1 := fun e he τ h => by
    obtain ⟨d, H⟩ := exists_fatGraph_homotopic hS he
    have h' := ((rewrites_of_homotopic H.symm).trans h).trans (rewrites_of_homotopic H)
    rw [mul_one, one_mul] at h'
    exact hM d τ h'
  have hc : ∀ e₁ ∈ topologicalGraphs o g, ∀ e₂ ∈ topologicalGraphs o g,
      ∀ ρ (h : Rewrites e₁ e₂ ρ), c e₁ e₂ = M (closedElement ρ h.1) := fun e₁ h₁ e₂ h₂ ρ h => by
    have hex : ∃ ρ, Rewrites e₁ e₂ ρ := ⟨ρ, h⟩
    have h' := hself e₁ h₁ _ (h.trans hex.choose_spec.symm)
    have e' : closedElement _ (h.trans hex.choose_spec.symm).1 =
        (closedElement _ hex.choose_spec.1)⁻¹ * closedElement ρ h.1 := rfl
    rw [e', map_mul, map_inv, inv_mul_eq_one] at h'
    exact (dif_pos hex).trans h'
  have hmul : ∀ e₁ ∈ topologicalGraphs o g, ∀ e₂ ∈ topologicalGraphs o g,
      ∀ e₃ ∈ topologicalGraphs o g, c e₁ e₃ = c e₂ e₃ * c e₁ e₂ := fun e₁ h₁ e₂ h₂ e₃ h₃ => by
    obtain ⟨ρ, hρ⟩ := exists_rewrites hS h₁ h₂
    obtain ⟨σ, hσ⟩ := exists_rewrites hS h₂ h₃
    rw [hc e₁ h₁ e₂ h₂ ρ hρ, hc e₂ h₂ e₃ h₃ σ hσ, hc e₁ h₁ e₃ h₃ _ (hρ.trans hσ), ← map_mul]
    rfl
  refine ⟨c, hc, hmul, fun e he => ?_⟩
  let β : Surface.homeoGroup o (∅ : Set S) →* B := MonoidHom.mk'
    (fun f => c (((f : S ≃ₜ S) : C(S, S)).comp e) e) fun f f' => by
      have hf := comp_mem_topologicalGraphs f he
      have hf' := comp_mem_topologicalGraphs f' he
      obtain ⟨ρ, hρ⟩ := exists_rewrites hS hf' he
      rw [show ((((f * f' : Surface.homeoGroup o (∅ : Set S)) : S ≃ₜ S) : C(S, S)).comp e) =
        ((f : S ≃ₜ S) : C(S, S)).comp ((((f' : S ≃ₜ S) : C(S, S)).comp e)) from rfl,
        hmul _ (comp_mem_topologicalGraphs f hf') _ hf _ he, hc _ hf' _ he ρ hρ,
        hc _ (comp_mem_topologicalGraphs f hf') _ hf ρ (hρ.comp _)]
  refine ⟨QuotientGroup.lift _ β fun f hf => ?_, fun f => rfl⟩
  have H : (((f : S ≃ₜ S) : C(S, S)).comp e).Homotopic e :=
    (Homeomorph.IsotopicThrough.homotopic (Homeomorph.mem_isotopicToOne.1 hf)).comp (.refl e)
  exact (hc _ (comp_mem_topologicalGraphs f he) _ he 1 (rewrites_of_homotopic H)).trans (map_one M)

end FurtherProofs.AlekseevSchomerus
