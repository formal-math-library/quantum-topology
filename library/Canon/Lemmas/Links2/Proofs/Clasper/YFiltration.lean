/-
The filtration of closed oriented 3-manifolds by families of graph claspers, and finite type
invariants: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.YModels
import Canon.Clasper.YFiltration
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Links2.Proofs.Clasper.OrientedDiffeomorphism
import Canon.Other.Proofs.FiniteType.ThreeManifold.GraphFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.GraphSchemeFiltration
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# The filtration of 3-manifolds by families of graph claspers

The closed oriented 3-manifolds that are `Y_1`-equivalent to a manifold `M` generate a free abelian
group.  It is filtered by the alternating sums of surgeries over the families of disjoint connected
graph claspers, and a homomorphism has finite type when it vanishes on a step of the filtration.
The proofs have claspers in box charts, manifolds up to homeomorphism and finitely supported
functions; the official notions have claspers in star charts, manifolds up to diffeomorphism and the
free abelian group.

## Main definitions and results

* `yEquivalent_iff`: `Y_n`-equivalence of the proofs is the official one.
* `groupEquiv M`: the isomorphism of the two groups that sends each manifold to itself.
* `map_yFiltration`: the isomorphism carries one filtration onto the other.
* `isYFiniteTypeInvariant_iff`: the finite type invariants are the same.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.YFiltration

/-- `Y_n`-equivalence of the proofs is the official `Y_n`-equivalence. -/
theorem yEquivalent_iff {n : ℕ} {M N : BordismB.ClosedOrientedManifold 3} :
    Canon.IsYEquivalent n M.toOther N.toOther ↔ YEquivalent n M N := by
  obtain ⟨_, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  constructor
  · have key : ∀ A B : Canon.ClosedOrientedManifold 3, Canon.IsYEquivalent n A B →
        YEquivalent n (.ofOther A) (.ofOther B) := by
      intro A B h
      induction h with
      | rel A B hr =>
        exact .rel _ _ (hr.imp (StarModel.isYSurgery hψ (A := .ofOther A) (B := .ofOther B))
          (OrientedDiffeomorphism.areOrientedHomeomorphic_iff (M := .ofOther A)
            (N := .ofOther B)).1)
      | refl A => exact .refl n _
      | symm A B _ ih => exact ih.symm
      | trans A B C _ _ ih ih' => exact ih.trans ih'
    exact key _ _
  · intro h
    induction h with
    | rel A B hr =>
      exact .rel _ _ (hr.imp ModelBridge.forthModel.isYSurgery
        OrientedDiffeomorphism.areOrientedHomeomorphic_iff.2)
    | refl A => exact .refl _
    | symm A B _ ih => exact .symm _ _ ih
    | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The bijection of the classes of manifolds that are `Y_1`-equivalent to `M`, each manifold going
to itself. -/
def classEquiv (M : BordismB.ClosedOrientedManifold 3) : YClass M ≃ Canon.YClass M.toOther :=
  Quot.congr (BordismB.ClosedOrientedManifold.otherEquiv.subtypeEquiv fun _ => yEquivalent_iff.symm)
    fun _ _ => OrientedDiffeomorphism.areOrientedHomeomorphic_iff.symm

/-- The isomorphism of the free abelian groups on the manifolds that are `Y_1`-equivalent to `M`. -/
def groupEquiv (M : BordismB.ClosedOrientedManifold 3) :
    FreeAbelianGroup (YClass M) ≃+ (Canon.YClass M.toOther →₀ ℤ) :=
  (FreeAbelianGroup.equivOfEquiv (classEquiv M)).trans (FreeAbelianGroup.equivFinsupp _)

/-- The isomorphism sends the class of a manifold to the class of this manifold. -/
theorem groupEquiv_of (M N : BordismB.ClosedOrientedManifold 3) (h : YEquivalent 1 M N) :
    groupEquiv M (FreeAbelianGroup.of (YClass.mk M N h)) =
      Finsupp.single (Quot.mk _ ⟨N.toOther, yEquivalent_iff.2 h⟩) 1 := by
  have e : FreeAbelianGroup.equivOfEquiv (classEquiv M) (FreeAbelianGroup.of (YClass.mk M N h)) =
      FreeAbelianGroup.of (classEquiv M (YClass.mk M N h)) := FreeAbelianGroup.map_of_apply _
  rw [groupEquiv, AddEquiv.trans_apply, e]
  exact FreeAbelianGroup.toFinsupp_of _

section Claspers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- A connected allowable official clasper is one of the proofs: with the same number of nodes, a
region inside the neighbourhood of the first, and a framed link that is the same up to a
diffeomorphism supported there. -/
theorem exists_boxClasper {G : GraphClasper o ∅} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hU : G.IsSurgeryTube U κ)
    (hl : Canon.IsFramedLinkTubes o.toOther (tubeCircleForm κ)) :
    ∃ (P : Canon.GraphClasper o.toOther) (i : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool)
      (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), P.IsConnected ∧ P.IsAllowable ∧ P.numNodes = G.numNodes ∧
      P.region ⊆ U ∧ Canon.IsOrientationPreserving o.toOther o.toOther Φ ∧ (∀ x ∉ U, Φ x = x) ∧
      P.IsCarriedLink Φ i (tubeCircleForm κ) := by
  obtain ⟨ends, twist, χ, hχ, rfl, hτ⟩ := hU.exists_isAtlas_circleForm
  obtain ⟨P, e, i, Φ, hk, -, hn, hadj, -, -, hreg, hor, hfix, -, -, hcar⟩ :=
    hχ.exists_toOther ModelBridge.forthModel hl hτ
  have hconn := hχ.connected_incidenceGraph hc
  have hsame : ∀ v w, P.InSameComponent v w := fun v w =>
    (G.inSameComponent_iff_reachable P (fun v w _ => hadj v w) v w).2 (hconn.preconnected _ _)
  refine ⟨P, i, Φ, ⟨?_, hsame⟩, ⟨fun v hv => ?_, fun v => ?_⟩, hn, hreg, hor, hfix, hcar⟩
  · obtain ⟨c⟩ := hconn.nonempty
    exact (e.symm c).pos
  · rw [hk v] at hv
    rcases hev : e v with l | d | u
    · simp [kindOf, hev] at hv
    · exact (Fin.cast ha.1 d).elim0
    · simp [kindOf, hev] at hv
  · refine ⟨e.symm (Sum.inr (Sum.inr ⟨0, ha.numNodes_pos hc.nonempty⟩)), hsame _ _, ?_⟩
    rw [hk, Equiv.apply_symm_apply]
    rfl

/-- Surgery on a family of framed links, each carried onto the link of its clasper by a
diffeomorphism supported in its own one of some disjoint sets, is surgery on the family of
claspers, also when the tubes leave these sets far from their cores. -/
theorem isFramedSurgery_iff_carried {ι : Type*} [Finite ι] {P : ι → Canon.GraphClasper o.toOther}
    {W : ι → Set M} (hW : Pairwise fun a b => Disjoint (W a) (W b))
    (hPW : ∀ a, (P a).region ⊆ W a) {κ : ι → Type*} {τ : ∀ a, κ a → Circle × ℂ → M}
    (hl : Canon.IsFramedLinkTubes o.toOther fun c : Σ a, κ a => τ c.1 c.2)
    (hτW : ∀ a i z w, ‖w‖ ≤ 1 → τ a i (z, w) ∈ W a)
    {Φ : ι → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : ∀ a, ∀ x ∉ W a, Φ a x = x)
    (hor : ∀ a, Canon.IsOrientationPreserving o.toOther o.toOther (Φ a))
    {e : ∀ a, κ a ≃ Fin (P a).numEdges × Bool} (h : ∀ a, (P a).IsCarriedLink (Φ a) (e a) (τ a))
    {ρ : ∀ a, Fin (P a).numEdges × Bool → Circle × ℂ → M} (hρ : ∀ a, (P a).IsSurgeryLink (ρ a)) :
    Canon.IsFramedSurgery o.toOther o'.toOther (fun c : Σ a, κ a => τ c.1 c.2) ↔
      Canon.IsFramedSurgery o.toOther o'.toOther
        fun c : Σ a, Fin (P a).numEdges × Bool => ρ c.1 c.2 := by
  obtain ⟨D, hD, hDeq, -⟩ := Canon.exists_diffeomorph_eqOn hW Φ hΦ hor
  have hDτ : ∀ a i z (w : ℂ), ‖w‖ ≤ 1 → D (τ a i (z, w)) = Φ a (τ a i (z, w)) :=
    fun a i z w hw => hDeq a (hτW a i z w hw)
  let ε : (Σ a, κ a) ≃ Σ a, Fin (P a).numEdges × Bool := Equiv.sigmaCongrRight e
  let τ' : ∀ a, Fin (P a).numEdges × Bool → Circle × ℂ → M := fun a i => D ∘ τ a ((e a).symm i)
  have hl' : Canon.IsFramedLinkTubes o.toOther
      fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2 :=
    have hs := hl.comp_injective ε.symm.injective
    { tube := fun c => (hs.tube c).comp_of_subset (subset_univ _) D.injective.injOn
        (fun p _ => D.isLocalDiffeomorph p) fun p _ => hD p
      disjoint := fun c d hne => by
        have := (disjoint_image_iff D.injective).2 (hs.disjoint hne)
        rwa [← range_comp, ← range_comp] at this
      finite := hs.finite }
  have hρl : Canon.IsFramedLinkTubes o.toOther
      fun c : Σ a, Fin (P a).numEdges × Bool => ρ c.1 c.2 :=
    { tube := fun c => (hρ c.1).1.tube c.2
      disjoint := by
        rintro ⟨a, i⟩ ⟨b, j⟩ hne
        show Disjoint (range (ρ a i)) (range (ρ b j))
        by_cases hab : a = b
        · subst hab
          exact (hρ a).1.disjoint fun he => hne (by rw [he])
        · exact (hW hab).mono ((((hρ a).2 i).1.trans interior_subset).trans (hPW a))
            ((((hρ b).2 j).1.trans interior_subset).trans (hPW b))
      finite := inferInstance }
  rw [← Canon.isFramedSurgery_comp_iff D hD, ← Canon.GraphClasper.isFramedSurgery_iff_family
    (fun a b hab => (hW hab).mono (hPW a) (hPW b)) hl' hρl (fun a i => ?_)
    (fun a i => ((hρ a).2 i).2.1) (fun a i z => ?_) fun a i z => ?_]
  · constructor
    · exact fun hs => hs.reindex ε.symm
    · intro hs
      have := hs.reindex ε
      rwa [show ((fun c : Σ a, Fin (P a).numEdges × Bool => τ' c.1 c.2) ∘ ε) =
        fun c : Σ a, κ a => D ∘ τ c.1 c.2 from funext fun ⟨a, i⟩ =>
          show (D ∘ τ a ((e a).symm (e a i))) = _ by rw [(e a).symm_apply_apply]] at this
  · have := (h a).core ((e a).symm i)
    rw [(e a).apply_symm_apply] at this
    rw [← this]
    exact congrArg range (funext fun z => hDτ a _ z 0 (by simp))
  · have := (h a).plane ((e a).symm i) z
    rw [(e a).apply_symm_apply] at this
    filter_upwards [this, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht ht'
    show D (τ a _ (z, (t : ℂ))) ∈ _
    rwa [hDτ a _ z t (by rw [Complex.norm_real]; exact abs_le.2 ht')]
  · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    exact ((hρ a).2 i).2.2 z t ht

end Claspers

/-- The isomorphism carries the alternating sums of the official families of claspers with `k` nodes
onto those of the proofs. -/
theorem image_isSchemeBracket (M : BordismB.ClosedOrientedManifold 3) (k : ℕ) :
    groupEquiv M '' {x | IsSchemeBracket M k x} = Canon.graphSchemeBrackets M.toOther k := by
  obtain ⟨_, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  have hsum : ∀ {m : ℕ} (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, YEquivalent 1 M (W s)), groupEquiv M (∑ s : Finset (Fin m),
        (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (YClass.mk M (W s) (hW s))) =
      ∑ s : Finset (Fin m), Finsupp.single
        (Quot.mk _ ⟨(W s).toOther, yEquivalent_iff.2 (hW s)⟩) ((-1) ^ s.card) := fun W hW => by
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_zsmul, groupEquiv_of]
    exact Finsupp.smul_single_one _ _
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, ⟨N, m, S, U, κ, W, hW, hN, hS, hd, hk, hs, rfl⟩, rfl⟩
    obtain ⟨σ, φ, g⟩ := (hs Finset.univ).isFramedSurgery
    have hl : ∀ i, Canon.IsFramedLinkTubes N.orientation.toOther (tubeCircleForm (κ i)) := fun i =>
      g.link.comp_injective (f := fun j => ⟨⟨i, Finset.mem_univ i⟩, j⟩) fun _ _ h => by
        simpa using h
    choose P e Φ hPc hPa hPn hPU hor hfix hcar using fun i =>
      exists_boxClasper (hS i).1 (hS i).2.1 (hS i).2.2 (hl i)
    choose ρ hρ _ using fun i => (P i).exists_canonicalLink
    refine ⟨N.toOther, yEquivalent_iff.2 hN, m, P, ρ,
      fun T => ⟨(W T).toOther, yEquivalent_iff.2 (hW T)⟩, fun i => ⟨hPc i, hPa i⟩,
      fun i j h => (hd h).mono (hPU i) (hPU j), by simp only [hPn, hk], hρ, fun T => ?_, hsum W hW⟩
    obtain ⟨σ, φ, g⟩ := (hs T).isFramedSurgery
    exact (isFramedSurgery_iff_carried (W := fun i : T => U i)
      (fun i j h => hd fun e => h (Subtype.ext e)) (fun i => hPU i) g.link
      (fun i j z w hw => (hS i).2.2.apply_mem j _ hw) (fun i => hfix i) (fun i => hor i)
      (fun i => hcar i) fun i => hρ i).1 ⟨σ, φ, g⟩
  · obtain ⟨N, hN, m, G, τ, P, hG, hd, hk, hτ, hs, rfl⟩ := hx
    obtain ⟨N, rfl⟩ := BordismB.ClosedOrientedManifold.otherEquiv.surjective N
    choose S U τ' D e hSc hSa hSn hU hκ hτU hfix hor hcar using fun i =>
      ModelBridge.backModel.exists_starClasper hψ (o := N.orientation) (G i) (hG i).1 (hG i).2
    refine ⟨_, ⟨N, m, S, U, fun i j => Canon.solidTorusCover (τ' i j), fun T => .ofOther (P T).1,
      fun T => yEquivalent_iff.1 (P T).2, yEquivalent_iff.1 hN,
      fun i => ⟨hSc i, hSa i, hκ i⟩, fun i j h => (hd h).mono (hU i) (hU j),
      (Finset.sum_congr rfl fun i _ => hSn i).trans hk, fun T => ?_, rfl⟩, hsum _ _⟩
    exact isTubeSurgery_of_isFramedSurgery ((Canon.GraphClasper.isFramedSurgery_iff_carried
      (W := fun i : T => (G i).region) (fun i j h => hd fun e => h (Subtype.ext e))
      (fun i => subset_rfl) (fun i j => (hτU i j).trans (hU i)) (fun i => hfix i) (fun i => hor i)
      (fun i => hcar i) fun i => hτ i).2 (hs T))

/-- **The isomorphism carries the official filtration onto the filtration of the proofs.** -/
theorem map_yFiltration (M : BordismB.ClosedOrientedManifold 3) (k : ℕ) :
    (yFiltration M k).map (groupEquiv M).toAddMonoidHom =
      Canon.graphSchemeFiltration M.toOther k := by
  rw [yFiltration, AddMonoidHom.map_closure]
  exact congrArg _ (image_isSchemeBracket M k)

/-- **The finite type invariants of the proofs are the official ones**: a homomorphism has type `d`
exactly when it has degree `d` on the official group. -/
theorem isYFiniteTypeInvariant_iff (M : BordismB.ClosedOrientedManifold 3) {A : Type*}
    [AddCommGroup A] (d : ℕ) (v : (Canon.YClass M.toOther →₀ ℤ) →+ A) :
    Canon.IsYFiniteTypeInvariant M.toOther d v ↔
      IsYInvariantOfDegree M d (v.comp (groupEquiv M).toAddMonoidHom) := by
  rw [Canon.IsYFiniteTypeInvariant, ← map_yFiltration, AddSubgroup.map_le_iff_le_comap]
  exact Iff.rfl

end Published2.Links.YFiltration
