import Canon.Lemmas.LatticeConjectures.Modular.RingCount
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Trace

/-!
# The trace of the operator of selected curves

For a nondegenerate braiding the rings round an edge are a basis of it, so the trace of the
operator of selected curves is a sum over a ring on each edge, each with the weight `D⁻²`, of a
product over the roots. At a root the rings close the open vertex; at a fusion root, where the
vertex is mirrored, the value is conjugate.

## Main definitions

* `LatticeConjectures.Modular.netRing`: a ring round an edge, on every object.
* `LatticeConjectures.Modular.netVertexSum`: the open vertex of a root closed by rings.

## Main results

* `LatticeConjectures.Modular.vertexTrace_netKernels`: the value of a vertex.
* `LatticeConjectures.Modular.trace_netOperator`: the trace.
* `LatticeConjectures.Modular.netVertexSum_eq`: the value written with mirrored edges.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)

/-- The rings round an edge for the selected curves. -/
abbrev NetRingIndex (e : E) : Type u :=
  RingIndex T (pointLabel L lab) (pointLabel L lab) (bundleWord L act dir e false)
    (bundleWord L act dir e true)

variable {T}

/-- The ring `s` round an edge, on every object. -/
noncomputable def netRing (B : T.Braiding) (e : E) (s : NetRingIndex L act dir T lab e)
    (A : T.Obj) : A ⟶ netBundle L act dir T lab e ⊗ A :=
  letI := B.braidedCategory
  openEdge (ringWord s.1 s.2.1 s.2.2.1 s.2.2.2) (labelEvaluation (T.dual s.1))
    (labelEvaluation s.2.1) A

variable {L act dir lab}

/-- A ring is natural in its object. -/
theorem netRing_naturality (B : T.Braiding) {e : E} (s : NetRingIndex L act dir T lab e)
    {A A' : T.Obj} (f : A ⟶ A') :
    f ≫ netRing L act dir lab B e s A' =
      netRing L act dir lab B e s A ≫ netBundle L act dir T lab e ◁ f :=
  letI := B.braidedCategory
  openEdge_naturality _ _ _ f

variable (L act dir lab)

/-- The open vertex of a root between the ring of the root edge and the adjoint rings of the
legs, summed over the labels of the legs with their dimensions. -/
noncomputable def netVertexSum (B : T.Braiding) (r : D) (out : Bool)
    (σ : ∀ e, NetRingIndex L act dir T lab e) : ℂ :=
  ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' *
    qtrace (netRing L act dir lab B _ (σ (Γ.edge r)) (simpleObj T a ⊗ simpleObj T a') ≫
      (netFamily L act dir lab B r out).app (simpleObj T a) (simpleObj T a') ≫
        (adjointHom (netRing L act dir lab B _ (σ (Γ.edge (Γ.firstLeg dir r))) (simpleObj T a)) ⊗ₘ
          adjointHom (netRing L act dir lab B _ (σ (Γ.edge (Γ.secondLeg dir r)))
            (simpleObj T a'))))

/-- The value written with the mirrored edges of the adjoint rings. -/
theorem netVertexSum_eq (B : T.Braiding) (r : D) (out : Bool)
    (σ : ∀ e, NetRingIndex L act dir T lab e) :
    letI := B.braidedCategory
    let sR := σ (Γ.edge r)
    let sA := σ (Γ.edge (Γ.firstLeg dir r))
    let sB := σ (Γ.edge (Γ.secondLeg dir r))
    let pt := pointLabel L lab
    netVertexSum L act dir lab B r out σ = ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' *
      qtrace (openEdge (ringWord sR.1 sR.2.1 sR.2.2.1 sR.2.2.2) (labelEvaluation (T.dual sR.1))
          (labelEvaluation sR.2.1) (simpleObj T a ⊗ simpleObj T a') ≫
        netBundle L act dir T lab (Γ.edge r) ◁ openVertex (vertexCups L act dir lab r out)
          (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 0))
          (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 1))
          (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 2))
          (simpleObj T a) (simpleObj T a') ≫
        (α_ _ _ _).inv ≫
          bundleCap (pointLabel_joinPoint (L := L) lab) B (bundleWord L act dir (Γ.edge r)) ▷ _ ≫
        (λ_ _).hom ≫
          (mirrorEdge
              (pairAdjoint (ringWord (pb := pt) (pt := pt) sA.1 sA.2.1 sA.2.2.1 sA.2.2.2))
              (adjointHom (labelEvaluation (T.dual sA.1))) (adjointHom (labelEvaluation sA.2.1))
              (simpleObj T a) ⊗ₘ
            mirrorEdge
              (pairAdjoint (ringWord (pb := pt) (pt := pt) sB.1 sB.2.1 sB.2.2.1 sB.2.2.2))
              (adjointHom (labelEvaluation (T.dual sB.1))) (adjointHom (labelEvaluation sB.2.1))
              (simpleObj T a'))) := by
  intro sR sA sB pt
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  refine congrArg (fun f => _ * qtrace f) (congrArg (netRing L act dir lab B _ sR _ ≫ ·) ?_)
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg₂ (· ⊗ₘ ·) (adjointHom_openEdge B _ _ _ _)
    (adjointHom_openEdge B _ _ _ _))) ?_
  simp only [netFamily, openFamily]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The value of a vertex of the selected curves between rings is the closed open vertex of its
root, conjugate at a fusion root. -/
theorem vertexTrace_netKernels (B : T.Braiding) {v : V} {r : D} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r) (σ : ∀ e, NetRingIndex L act b.1 T lab e) :
    vertexTrace v (netKernels L act lab B b) (fun d => ringFamily B (σ (Γ.edge d))) =
      if b.1 (Γ.edge r) = r then star (netVertexSum L act b.1 lab B r true σ)
      else netVertexSum L act b.1 lab B r false σ := by
  by_cases ho : b.1 (Γ.edge r) = r
  · rw [if_pos ho]
    refine (vertexTrace_fuse hΓ hrv hr ho (K := netKernels L act lab B b) (if_pos ho)
      (netRing L act b.1 lab B _ (σ (Γ.edge r))) (fun a => rfl)
      (netRing_naturality B (σ (Γ.edge r)))).trans ?_
    simp only [netVertexSum, star_sum, star_mul', ← qtrace_adjointHom, adjointHom_comp,
      adjointHom_tensorHom, adjointHom_adjointHom, SplitFamily.mirror, Category.assoc,
      Complex.star_def, Complex.conj_ofReal]
    rfl
  · rw [if_neg ho]
    exact vertexTrace_split hΓ hrv hr ho (K := netKernels L act lab B b) (if_neg ho)
      (netRing L act b.1 lab B _ (σ (Γ.edge r))) (fun a => rfl)
      (netRing_naturality B (σ (Γ.edge r)))

open Classical in
/-- **The trace of the operator of selected curves**: a ring on each edge with the weight `D⁻²`,
and at each root its closed open vertex, conjugate at a fusion root. -/
theorem trace_netOperator {B : T.Braiding} (hB : B.IsNondegenerate) :
    LinearMap.trace ℂ _ (netOperator L act lab B b).toLinearMap =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)⁻¹) ^ Fintype.card E *
        ∑ σ : ∀ e, NetRingIndex L act b.1 T lab e,
          ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
            if b.1 (Γ.edge r) = r then star (netVertexSum L act b.1 lab B r true σ)
            else netVertexSum L act b.1 lab B r false σ := by
  rw [netOperator, trace_networkOperator (X := netBundle L act b.1 T lab)
    (S := NetRingIndex L act b.1 T lab) hΓ _ (fun e => ringFamily B) (fun _ _ =>
        ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ))
    (fun _ _ => Complex.ofReal_ne_zero.mpr (Finset.sum_pos
      (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a)) ⟨T.one, Finset.mem_univ _⟩).ne')
    (fun e => card_ringIndex B) (fun e => sum_qdim_mul_ringFamily B hB), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_const, Finset.card_univ]
  · refine (Finset.prod_bij (fun r _ => Γ.vert r) (fun r _ => Finset.mem_univ _)
      (fun r hr r' hr' h => b.2.isRoot_unique hΓ h (Finset.mem_filter.1 hr).2
        (Finset.mem_filter.1 hr').2) (fun v _ => ?_) fun r hr => ?_).symm
    · obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, hrv⟩
    · exact (vertexTrace_netKernels L act lab hΓ B rfl (Finset.mem_filter.1 hr).2 σ).symm

end LatticeConjectures.Modular
