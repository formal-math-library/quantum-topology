/-
A diagram whose upper system moves to one with a circle off the lower circles has no hat homology.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.HatGroupMoves
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.RelativeAdmissible
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Diagrams without hat homology

Let the upper circles of a based diagram with one basepoint be a complete system of the surface
without it, and let isotopies and handleslides there lead to a system with a circle that misses
the lower circles and, with them, still leaves the basepoint in every component.  An isotopy of
the lower circles puts all systems of the chain in admissible position, and a second one puts the
last system in an admissible position in which that circle is still missed.  The last diagram has
no generators, so the first one has trivial hat groups.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Sections 5, 7 and 9.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_subsingleton_hatGroup`: the hat groups are trivial.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter TopologicalSpace HeegaardFloer FloerAnalysis FarFloer
open FarFloer.Based FarFloer.Based.Isotopy
open Manifold3 (circleSet IsAdmissibleDiagram)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A relation along a chain holds along a finite sequence. -/
theorem exists_sequence {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (N : ℕ) (f : Fin (N + 1) → α), f 0 = a ∧ f (Fin.last N) = b ∧
      ∀ k : Fin N, r (f k.castSucc) (f k.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun k => k.elim0⟩
  | @head a c hac _ ih =>
    obtain ⟨N, f, h0, hN, hf⟩ := ih
    refine ⟨N + 1, Fin.cons a f, rfl, ?_, Fin.cases ?_ fun k => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hN]
    · rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero]
      simpa [h0] using hac
    · simpa [← Fin.succ_castSucc] using hf k

variable (D : BasedDiagram)

/-- The surface of a based diagram without its basepoints. -/
def punctured : Opens D.Surface :=
  ⟨(range D.w)ᶜ, (finite_range D.w).isClosed.isOpen_compl⟩

variable {D}

/-- A circle of the surface without the basepoints is a circle of the surface. -/
theorem isSmoothEmbedding_val {c : Circle → punctured D}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have := SmoothEmbedding.isManifold_real (punctured D)
  obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨contMDiff_subtype_val.comp h₁, Subtype.val_injective.comp h₂, fun u v w e => h₃ u ?_⟩
  rw [mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (h₁.mdifferentiableAt (by simp))] at e
  erw [Manifold.mfderiv_opens_subtype_val] at e
  exact e

/-- A complete system of the surface without the one basepoint is a family of the diagram. -/
theorem isDiagramFamily_of_isCompleteSystem (hk : D.k = 1) {δ : Fin D.d → Circle → punctured D}
    (h : Sutured.Slides.IsCompleteSystem δ) :
    IsDiagramFamily D fun i => Subtype.val ∘ δ i := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨m⟩ : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
  set K := circleSet fun i => Subtype.val ∘ δ i with hKdef
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ δ i) := fun i =>
    isSmoothEmbedding_val (h.isSmoothEmbedding i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hemb i).isEmbedding.continuous).isClosed
  have hw : ∀ k, D.w k ∉ K := fun k hk => by
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hk
    exact (δ i u).2 ⟨k, hu.symm⟩
  refine ⟨hemb, fun i j hij => ?_, hw, fun p hp => ⟨m, ?_, fun k _ => Subsingleton.elim k m⟩⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective Subtype.val_injective (h.disjoint hij)
  by_cases hpw : p ∈ range D.w
  · obtain ⟨k, rfl⟩ := hpw
    rw [Subsingleton.elim k m]
    exact mem_connectedComponentIn (hw m)
  set C := connectedComponentIn Kᶜ p with hC
  by_contra hm
  have hmC : D.w m ∉ closure C := fun hc => by
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hc _ hK.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn (hw m))
    refine hm ?_
    rw [hC, connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn (hw m)
  let q : punctured D := ⟨p, hpw⟩
  have hq : q ∉ ⋃ i, range (δ i) := fun hq => hp (by
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, u, congrArg Subtype.val hu⟩)
  have hsub : Subtype.val '' connectedComponentIn (⋃ i, range (δ i))ᶜ q ⊆ C := by
    refine (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨q, mem_connectedComponentIn hq, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩ hzK
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hzK
    exact connectedComponentIn_subset _ _ hz (mem_iUnion.2 ⟨i, u, Subtype.ext hu⟩)
  have himg : Subtype.val '' (Subtype.val ⁻¹' closure C : Set (punctured D)) = closure C := by
    refine (image_preimage_eq_inter_range).trans ?_
    rw [Subtype.range_val, inter_comm]
    refine inter_eq_right.2 fun z hz => ?_
    rintro ⟨k, rfl⟩
    exact hmC (Subsingleton.elim k m ▸ hz)
  exact h.reaches q hq (IsCompact.of_isClosed_subset
    (Subtype.isCompact_iff.2 (himg.symm ▸ isClosed_closure.isCompact)) isClosed_closure
    (closure_minimal (image_subset_iff.1 (hsub.trans subset_closure))
      (isClosed_closure.preimage continuous_subtype_val)))

/-- An isotopy of the surface without the basepoints avoids them. -/
theorem isSmoothCircleIsotopy_val {δ ε : Fin D.d → Circle → punctured D}
    (h : IsSmoothCircleIsotopy ∅ δ ε) :
    IsSmoothCircleIsotopy (range D.w) (fun i => Subtype.val ∘ δ i)
      fun i => Subtype.val ∘ ε i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hr : ∀ G : Fin D.d → Circle → punctured D,
      (range fun i => range fun u => (G i u : D.Surface)) =
        image Subtype.val '' range (range ∘ G) := fun G => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp Subtype.val (G i))
  refine ⟨fun i => Subtype.val ∘ F i, fun i => contMDiff_subtype_val.comp (hF i), ?_, ?_,
    fun t hmem => ⟨fun i => ⟨isSmoothEmbedding_val ((ht t hmem).1 i).1,
      disjoint_left.2 fun x hx hz => by
        obtain ⟨u, rfl⟩ := hx
        exact (F i (t, u)).2 hz⟩, fun i j hij => ?_⟩⟩
  · exact (hr fun i u => F i (0, u)).trans ((congrArg _ h0).trans (hr δ).symm)
  · exact (hr fun i u => F i (1, u)).trans ((congrArg _ h1).trans (hr ε).symm)
  · show Disjoint (range (Subtype.val ∘ fun u => F i (t, u)))
      (range (Subtype.val ∘ fun u => F j (t, u)))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective ((ht t hmem).2 hij)

/-- A handleslide of the surface without the basepoints avoids them. -/
theorem isSmoothHandleslide_val {δ ε : Fin D.d → Circle → punctured D}
    (h : IsSmoothHandleslide ∅ δ ε) :
    IsSmoothHandleslide (range D.w) (fun i => Subtype.val ∘ δ i)
      fun i => Subtype.val ∘ ε i := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, -, hdis, hbd⟩ := h
  refine ⟨σ, i, j, hij, fun l hlj => ?_, U, Subtype.val ∘ P, hU, hsub,
    Subtype.val_injective.comp_injOn hinj, contMDiff_subtype_val.comp_contMDiffOn hP,
    fun ζ hζ => ?_, ?_, fun l hli hlj => ?_, ?_⟩
  · simp only [range_comp, hl l hlj]
  · rw [mfderiv_comp ζ ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hP.contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))]
    erw [Manifold.mfderiv_opens_subtype_val]
    exact fun v w e => hdiff ζ hζ e
  · rw [image_comp]
    exact disjoint_left.2 fun _ ⟨z, _, hz⟩ hw => z.2 (hz ▸ hw)
  · rw [image_comp, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective (hdis l hli hlj)
  · simp only [image_comp, range_comp]
    have := congrArg (fun A => image Subtype.val '' A) hbd
    simpa only [image_insert_eq, image_singleton] using this

/-- **The hat groups are trivial** when the upper system is joined to one with a circle off the
lower circles which, with them, leaves the basepoint in every component. -/
theorem exists_subsingleton_hatGroup (hk : D.k = 1) (hD : D.IsAdmissible)
    {γ : Fin D.d → Circle → punctured D} {m : ℕ} {γ' : Fin m → Circle → punctured D}
    (hu : ∀ j, Subtype.val ∘ γ j = D.upper j) (hγ : Sutured.Slides.IsCompleteSystem γ)
    (hjoin : Sutured.Slides.SystemsJoined γ γ') {i : Fin m}
    (hdis : Disjoint (range (Subtype.val ∘ γ' i)) (circleSet D.lower))
    (hcomp : ∀ p ∉ circleSet D.lower ∪ range (Subtype.val ∘ γ' i),
      ∃ y ∈ range D.w,
        y ∈ connectedComponentIn (circleSet D.lower ∪ range (Subtype.val ∘ γ' i))ᶜ p)
    (A : AnalyticData D) :
    ∃ o : Systems A, A.HoldsForGenericPath fun J => Subsingleton (hatGroup o J) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hwf : (range D.w).Finite := finite_range D.w
  have hdense : Dense (range D.w)ᶜ :=
    FloerAnalysis.Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) hwf
  have hlow := isDiagramFamily_lower D
  have hloww : ∀ j, Disjoint (range (D.lower j)) (range D.w) := fun j =>
    disjoint_left.2 fun x hx ⟨k, hk⟩ => D.w_notMem k (Or.inl (mem_iUnion.2 ⟨j, hk ▸ hx⟩))
  obtain ⟨σ, hσ⟩ := hjoin
  obtain ⟨N, f, hf0, hfN, hf⟩ := exists_sequence hσ
  have hfc : ∀ k, Sutured.Slides.IsCompleteSystem (f k) := Fin.cases (hf0 ▸ hγ) fun k => (hf k).2.1
  set a : Fin (N + 1) → Fin D.d → Circle → D.Surface := fun k j => Subtype.val ∘ f k j with hadef
  have ha : ∀ k, IsDiagramFamily D (a k) := fun k => isDiagramFamily_of_isCompleteSystem hk (hfc k)
  have haw : ∀ k, Disjoint (range D.w) (circleSet (a k)) := fun k =>
    disjoint_left.2 fun x ⟨l, hl⟩ hx => (ha k).w_notMem l (hl ▸ hx)
  have ha0 : a 0 = D.upper := funext fun j => by simp only [hadef, hf0, hu]
  -- one position of the lower circles for the whole chain
  obtain ⟨L, -, Φ, hΦ⟩ := FloerAnalysis.Isotopy.exists_ambientIsotopy_admissible
    (fun k => (ha k).isSmoothEmbedding) (fun k => (ha k).disjoint) D.lower_isSmoothEmbedding
    D.lower_disjoint hwf.isClosed subset_rfl (fun x _ => hdense x) haw
    (disjoint_left.2 fun x ⟨l, hl⟩ hx => hlow.w_notMem l (hl ▸ hx))
    (fun y _ => Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank
      ((isClosed_iUnion_of_finite fun j =>
        (isCompact_range (D.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed
        ).isOpen_compl.connectedComponentIn) isPreconnected_connectedComponentIn
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hwf)
    (fun k => (ha k).exists_mem) hlow.exists_mem
  have hiso : IsSmoothCircleIsotopy (range D.w) D.lower fun j => Φ.map 1 ∘ D.lower j :=
    FarFloer.Signs.isSmoothCircleIsotopy_of_diffeotopy D.lower_isSmoothEmbedding
      D.lower_disjoint hloww Φ.map Φ.contMDiff_map Φ.map_zero
      fun s x hx => Φ.map_eq_self s x (Or.inl hx)
  have ha' : IsDiagramFamily D fun j => Φ.map 1 ∘ D.lower j :=
    hlow.move hwf.isClosed subset_rfl hiso
      (fun j => (D.lower_isSmoothEmbedding j).diffeomorph_comp (Φ.map 1))
      fun j j' h => by
        simp only [range_comp]
        exact disjoint_image_of_injective (Φ.map 1).injective (D.lower_disjoint h)
  set P : Fin (N + 1) → BasedDiagram := fun k =>
    withCircles ha' (ha k) (FloerAnalysis.Isotopy.crosses_swap (hΦ k).1) with hPdef
  have hP : ∀ k, (P k).IsAdmissible := fun k => (hΦ k).2.2
  have hR := moves_hatGroups.1
  have hchain : ∀ k, OneBasepoint HasSameHatGroups D (P k) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨rfl, fun _ => hasSameHatGroups_of_isotopic hk hD ha' (ha 0) _ (hP 0) hiso ?_⟩
      rw [ha0]
      exact FarFloer.Signs.isSmoothCircleIsotopy_of_diffeotopy D.upper_isSmoothEmbedding
        D.upper_disjoint (fun j => disjoint_left.2 fun x hx hxw => by
          obtain ⟨l, rfl⟩ := hxw
          exact D.w_notMem l (Or.inr (mem_iUnion.2 ⟨j, hx⟩)))
        (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) contMDiff_snd (fun _ => rfl)
        fun _ _ _ => rfl
    | succ k ih =>
      refine hR.trans ih ⟨rfl, fun _ => ?_⟩
      have hak : ∀ l, IsDiagramFamily (P l) fun j => Φ.map 1 ∘ D.lower j := fun l =>
        ⟨ha'.1, ha'.2, ha'.3, ha'.4⟩
      have hc : ∀ l l', IsDiagramFamily (P l) (a l') := fun l l' =>
        ⟨(ha l').1, (ha l').2, (ha l').3, (ha l').4⟩
      rcases (hf k).2.2 with h | h
      · exact hasSameHatGroups_of_isotopic (D := P k.castSucc) hk (hP _) (hak _) (hc _ k.succ)
          (FloerAnalysis.Isotopy.crosses_swap (hΦ _).1) (hP k.succ)
          ((MOV.isSmoothCircleIsotopy_symm hiso |> MOV.isSmoothCircleIsotopy_trans) hiso)
          (isSmoothCircleIsotopy_val h)
      · exact hasSameHatGroups_of_upperSlide (D := P k.succ) hk (hP _) (hak _) (hc _ k.castSucc)
          (FloerAnalysis.Isotopy.crosses_swap (hΦ _).1) (hP k.castSucc) rfl
          (isSmoothHandleslide_val h)
  -- the last system in a position that still misses the circle
  set E := range (Subtype.val ∘ γ' i) with hEdef
  have hE : IsClosed E :=
    (isCompact_range ((continuous_subtype_val.comp
      ((hfc (Fin.last N)).isSmoothEmbedding (σ.symm i)).isEmbedding.continuous).congr fun u => by
        simp [hfN])).isClosed
  obtain ⟨L', -, hL', Ψ, hx', hadm, -⟩ := FarFloer.Isotopy.exists_ambientIsotopy_admissible_transverse
    (ha (Fin.last N)).isSmoothEmbedding (ha (Fin.last N)).disjoint D.lower_isSmoothEmbedding
    D.lower_disjoint (b := range D.w) (P := range D.w ∪ E) (E := ∅) (hwf.isClosed.union hE)
    subset_union_left (haw _)
    (disjoint_union_left.2 ⟨disjoint_left.2 fun x ⟨l, hl⟩ hx => hlow.w_notMem l (hl ▸ hx), hdis⟩)
    (fun x hx => by
      obtain ⟨y, hy, hyC⟩ := hcomp x fun h => hx (h.elim Or.inl fun h => Or.inr (Or.inr h))
      set C₀ := connectedComponentIn (circleSet D.lower ∪ E)ᶜ x with hC₀
      have hopen : IsOpen C₀ := ((isClosed_iUnion_of_finite fun j =>
        (isCompact_range (D.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed
        ).union hE).isOpen_compl.connectedComponentIn
      refine ⟨y, hy, closure_mono ?_ (hdense.open_subset_closure_inter hopen hyC)⟩
      have hx0 : x ∈ C₀ \ range D.w := ⟨mem_connectedComponentIn fun h => hx
        (h.elim Or.inl fun h => Or.inr (Or.inr h)), fun h => hx (Or.inr (Or.inl h))⟩
      rintro z ⟨hzC, hzw⟩
      refine (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank hopen
        isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
        hwf).subset_connectedComponentIn hx0 ?_ ⟨hzC, hzw⟩
      rintro z ⟨hz, hzw⟩ (h | h | h)
      exacts [connectedComponentIn_subset _ _ hz (Or.inl h), hzw h,
        connectedComponentIn_subset _ _ hz (Or.inr h)])
    (ha _).exists_mem hlow.exists_mem
    fun _ _ => ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, by simp⟩
  have hfix : ∀ x ∈ range D.w ∪ E, ∀ s, Ψ.map s x = x := fun x hx s =>
    Ψ.map_eq_self s x fun h => disjoint_left.1 hL' h hx
  have hiso' : IsSmoothCircleIsotopy (range D.w) D.lower fun j => Ψ.map 1 ∘ D.lower j :=
    FarFloer.Signs.isSmoothCircleIsotopy_of_diffeotopy D.lower_isSmoothEmbedding
      D.lower_disjoint hloww Ψ.map Ψ.contMDiff_map Ψ.map_zero
      fun s x hx => hfix x (Or.inl hx) s
  have ha'' : IsDiagramFamily D fun j => Ψ.map 1 ∘ D.lower j :=
    hlow.move hwf.isClosed subset_rfl hiso'
      (fun j => (D.lower_isSmoothEmbedding j).diffeomorph_comp (Ψ.map 1))
      fun j j' h => by
        simp only [range_comp]
        exact disjoint_image_of_injective (Ψ.map 1).injective (D.lower_disjoint h)
  set Q := withCircles ha'' (ha (Fin.last N)) (FloerAnalysis.Isotopy.crosses_swap hx') with hQdef
  have hQ : Q.IsAdmissible := fun φ hφ hpos x hx =>
    hadm φ (FloerAnalysis.isPeriodicDomain_swap hφ) (fun y hy => hpos y (by rwa [union_comm] at hy))
      x (by rwa [union_comm] at hx)
  have hPQ : HasSameHatGroups (P (Fin.last N)) Q :=
    hasSameHatGroups_of_isotopic (D := P (Fin.last N)) hk (hP _)
      (c := a (Fin.last N)) ⟨ha''.1, ha''.2, ha''.3, ha''.4⟩
      ⟨(ha _).1, (ha _).2, (ha _).3, (ha _).4⟩ (FloerAnalysis.Isotopy.crosses_swap hx') hQ
      (MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso) hiso')
      (FarFloer.Signs.isSmoothCircleIsotopy_of_diffeotopy (ha _).isSmoothEmbedding
        (ha _).disjoint (fun j => ((haw _).mono_right
          (subset_iUnion (fun j => range (a (Fin.last N) j)) j)).symm)
        (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) contMDiff_snd (fun _ => rfl)
        fun _ _ _ => rfl)
  have hsame := (hR.trans (hchain (Fin.last N)) (show OneBasepoint HasSameHatGroups (P (Fin.last N)) Q from ⟨rfl, fun _ => hPQ⟩)).2 hk
  have : IsEmpty Q.Generator := ⟨fun x => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    obtain ⟨q, hq, hqx⟩ := x.2.2
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    obtain ⟨u, hu⟩ := hp (τ (σ.symm i))
    have hqE : q (σ.symm i) ∈ E := by
      obtain ⟨v, hv⟩ := hq (σ.symm i)
      exact ⟨v, by simpa [hadef, hfN, Q] using hv⟩
    rw [congrFun hτ, Function.comp_apply, ← hu] at hqE
    refine disjoint_right.1 hdis (mem_iUnion.2 ⟨τ (σ.symm i), u, ?_⟩) hqE
    exact ((Ψ.map 1).injective (hfix _ (Or.inr hqE) 1)).symm⟩
  obtain ⟨A'⟩ := nonempty_analyticData Q
  obtain ⟨o'⟩ := FarFloer.Based.nonempty_systems A'
  obtain ⟨o, ho⟩ := hsame.1 A A' o'
  obtain ⟨J', hJ', -⟩ := A'.exists_of_holdsForGenericPath ho ho
  exact ⟨o, hJ'.mono fun J ⟨e⟩ => by
    have : Subsingleton (hatGroup o' J') := (Submodule.mkQ_surjective _).subsingleton
    exact e.symm.toEquiv.subsingleton⟩

end FloerTheory.BorderedUniqueness.Extend

end
