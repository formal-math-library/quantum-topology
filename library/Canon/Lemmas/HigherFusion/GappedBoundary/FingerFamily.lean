import Canon.Lemmas.HigherFusion.GappedBoundary.FingerPush

/-!
# Families of pushed products with a half-interval

Over intervals moving with a time, the product of a framed manifold with a line pushed along a
function is a family of framed bordisms, when it stays over the box of the manifold and is cut
transversally.

## Main definitions

* `HigherFusion.Push.IsCell`: the conditions over moving intervals.
* `HigherFusion.Push.graph`: the graph of the pushed family.

## Main results

* `HigherFusion.Push.exists_strSimplex`: the pushed family is a family of framed bordisms.
-/

open CategoryTheory Bundle Filter Topology Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold

namespace Push

variable {n r l : ℕ} {K : Fin n → ℕ} {kk kk' : Fin (n + 1) → ℕ} (P : Push n r)
  (k : Fin (n + 1)) (c : ℝ)

/-- A point of `ℝ^r × ℝ^n` over the vertex. -/
def atVertex (y : (Fin r → ℝ) × (Fin n → ℝ)) : Total r n 0 :=
  (y.1, y.2, ExtSimplex.vertex 0)

/-- Every point over the one point of the simplex is over the vertex. -/
theorem atVertex_fst (x : Total r n 0) : atVertex (x.1, x.2.1) = x :=
  Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0)

/-- The conditions under which the pushed product gives cells over intervals moving from `J` to
`J'` at the times in `T`: it is bounded, stays over the box of the manifold, and is cut
transversally, also inside the hyperplane. -/
structure IsCell (T : Set ℝ) (J J' : ∀ i, IntSimplex (kk i) 0) : Prop where
  times : T ⊆ Set.Icc (0 : ℝ) 1
  bounded : ∃ C, ∀ y, atVertex y ∈ σ.M → |P.height y| ≤ C
  over_box : ∀ τ ∈ T, ∀ y, atVertex y ∈ closure σ.M → ∀ a,
    (P.pos k c (τ, y, a)).2 ∈ BdryChart.box J J' τ → (atVertex y).2 ∈ boxFamily σ.I
  cut : ∀ i j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M → ∀ a,
    (P.pos k c (τ, y, a)).2 ∈ BdryChart.box J J' τ →
    BdryChart.intA J J' τ i j ≤ (P.pos k c (τ, y, a)).2 i →
    (P.pos k c (τ, y, a)).2 i ≤ BdryChart.intB J J' τ i j →
      ∀ t : Fin (n + 1) → ℝ, ∃ v ∈ verticalSpace σ.M (atVertex y), ∃ b,
        ∀ m, i ≤ m → (P.deriv k c (τ, y, a) (v, b)).2 m = t m
  cut_wall : ∀ i j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M → ∀ a,
    (P.pos k c (τ, y, a)).2 ∈ BdryChart.box J J' τ → (P.pos k c (τ, y, a)).1 0 = 0 →
    BdryChart.intA J J' τ i j ≤ (P.pos k c (τ, y, a)).2 i →
    (P.pos k c (τ, y, a)).2 i ≤ BdryChart.intB J J' τ i j →
      ∃ v ∈ verticalSpace σ.M (atVertex y), ∃ b, (P.deriv k c (τ, y, a) (v, b)).1 0 ≠ 0 ∧
        ∀ m, i ≤ m → (P.deriv k c (τ, y, a) (v, b)).2 m = 0

variable {P k c σ} {w : Fin (l + 1) → ℝ} {T : Set ℝ} {J J' : ∀ i, IntSimplex (kk i) 0}

/-- The conditions pass to selected intervals. -/
theorem IsCell.reindex (h : P.IsCell k c σ T J J') (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) :
    P.IsCell k c σ T (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i)) where
  times := h.times
  bounded := h.bounded
  over_box τ hτ y hy a ha := h.over_box τ hτ y hy a (BdryChart.mem_box_of_reindex g (h.times hτ) ha)
  cut i j τ hτ y hy a ha := h.cut i (g i j) τ hτ y hy a (BdryChart.mem_box_of_reindex g
      (h.times hτ) ha)
  cut_wall i j τ hτ y hy a ha :=
    h.cut_wall i (g i j) τ hτ y hy a (BdryChart.mem_box_of_reindex g (h.times hτ) ha)

variable (P k c σ w)

/-- The manifold of the pushed product over moving intervals. -/
def manifold (J J' : ∀ i, IntSimplex (kk i) 0) : Set (Total (r + 1) (n + 1) l) :=
  {x | x.2.1 ∈ BdryChart.box J J' (ExtSimplex.stepTime w x.2.2) ∧
    atVertex (P.coord k (ExtSimplex.stepTime w x.2.2, x.1, x.2.1)).1 ∈ σ.M ∧
      P.pos k c (ExtSimplex.stepTime w x.2.2, P.coord k (ExtSimplex.stepTime w x.2.2, x.1, x.2.1))
        = (x.1, x.2.1)}

/-- The parametrisation as a map into the ambient vector space. -/
def embedding (e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)) :
    Ambient (r + 1) (n + 1) l :=
  ((P.pos k c (BdryChart.ambientTime w e.2, e.1)).1,
    (P.pos k c (BdryChart.ambientTime w e.2, e.1)).2, e.2)

/-- The parameters of a point. -/
def param (x : Total (r + 1) (n + 1) l) :
    (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) :=
  (P.coord k (ExtSimplex.stepTime w x.2.2, x.1, x.2.1), x.2.2.1)

/-- The parameters over the manifold. -/
def params : Set ((((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)) :=
  {e | atVertex e.1.1 ∈ σ.M ∧ ∑ i, e.2 i = 1}

/-- The embedding is smooth. -/
theorem contDiff_embedding : ContDiff ℝ ∞ (P.embedding k c w) := by
  have h : ContDiff ℝ ∞ fun e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) =>
      P.pos k c (BdryChart.ambientTime w e.2, e.1) :=
    (P.contDiff_pos k c).comp
      (((BdryChart.contDiff_ambientTime w).comp contDiff_snd).prodMk contDiff_fst)
  exact h.fst.prodMk (h.snd.prodMk contDiff_snd)

/-- The derivative of the embedding. -/
theorem fderiv_embedding (e u : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (P.embedding k c w) e u =
      ((fderiv ℝ (P.pos k c) (BdryChart.ambientTime w e.2, e.1)
          (fderiv ℝ (BdryChart.ambientTime w) e.2 u.2, u.1)).1,
        (fderiv ℝ (P.pos k c) (BdryChart.ambientTime w e.2, e.1)
          (fderiv ℝ (BdryChart.ambientTime w) e.2 u.2, u.1)).2, u.2) := by
  have h : HasFDerivAt (fun e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) =>
      P.pos k c (BdryChart.ambientTime w e.2, e.1))
      ((fderiv ℝ (P.pos k c) (BdryChart.ambientTime w e.2, e.1)).comp
        (((fderiv ℝ (BdryChart.ambientTime w) e.2).comp (ContinuousLinearMap.snd ℝ _ _)).prod
          (ContinuousLinearMap.fst ℝ _ _))) e :=
    ((P.contDiff_pos k c).differentiable (by simp) _).hasFDerivAt.comp e
      ((((BdryChart.contDiff_ambientTime w).differentiable (by simp) _).hasFDerivAt.comp e
        hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have he : HasFDerivAt (P.embedding k c w) _ e := h.fst.prodMk (h.snd.prodMk hasFDerivAt_snd)
  rw [he.fderiv]
  rfl

/-- The derivative of the embedding on a vector without simplex component. -/
theorem fderiv_embedding_vertical (e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ))
    (v : ((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) :
    fderiv ℝ (P.embedding k c w) e (v, 0) =
      ((P.deriv k c (BdryChart.ambientTime w e.2, e.1) v).1,
        (P.deriv k c (BdryChart.ambientTime w e.2, e.1) v).2, 0) := by
  simp [fderiv_embedding, deriv]

/-- The derivative of the embedding is injective. -/
theorem fderiv_embedding_injective (e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)) :
    Function.Injective (fderiv ℝ (P.embedding k c w) e) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v, u⟩ h
  have hu : u = 0 := by
    rw [fderiv_embedding] at h
    exact congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.2) h
  subst hu
  rw [fderiv_embedding_vertical] at h
  have hv : P.deriv k c (BdryChart.ambientTime w e.2, e.1) v = 0 :=
    Prod.ext (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.1) h)
      (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.1) h)
  rw [(injective_iff_map_eq_zero _).1 (P.deriv_injective k c _) v hv]
  rfl

/-- The parameters over a manifold form a submanifold, whose tangent vectors are those of the
manifold with any height and a direction of the simplex. -/
theorem exists_isLocalEquation_params {e : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)}
    (he : e ∈ params σ) :
    ∃ (d : ℕ) (F : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ),
      d + (n + 1 + l) =
          Module.finrank ℝ ((((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ)) ∧
        IsLocalEquation (params σ) e F ∧
        ∀ u, fderiv ℝ F e u = 0 ↔
          u.1.1 ∈ verticalSpace σ.M (atVertex e.1.1) ∧ ∑ i, u.2 i = 0 := by
  let sumL : (Fin (l + 1) → ℝ) →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun _ => ∑ i, ContinuousLinearMap.proj i
  let κ : (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] Ambient r n 0 :=
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod
        (sumL.comp (ContinuousLinearMap.snd ℝ _ _)))
  have hκ : ∀ z, κ z = (z.1.1.1, z.1.1.2, fun _ => ∑ i, z.2 i) := fun z => by
    simp [κ, sumL]
  have hsurj : ∀ a, ∃ z, κ z = a := fun a => ⟨(((a.1, a.2.1), 0), Pi.single 0 (a.2.2 0)), by
    rw [hκ]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    simp [Fin.fin_one_eq_zero i]⟩
  have hv : ∀ s : ExtSimplex 0, s.1 = fun _ : Fin 1 => (1 : ℝ) := fun s =>
    funext fun i => by simpa [Fin.fin_one_eq_zero i] using s.2
  have hset : κ ⁻¹' (Total.toAmbient '' σ.M) = params σ := by
    ext z
    constructor
    · rintro ⟨x, hx, hxz⟩
      rw [hκ] at hxz
      have h₁ : (x.1, x.2.1) = z.1.1 :=
        Prod.ext (congrArg Prod.fst hxz :) (congrArg (fun a : Ambient r n 0 => a.2.1) hxz :)
      refine ⟨h₁ ▸ (atVertex_fst x).symm ▸ hx, ?_⟩
      have h₂ := congrFun (congrArg (fun a : Ambient r n 0 => a.2.2) hxz) 0
      exact h₂.symm.trans (congrFun (hv x.2.2) 0)
    · rintro ⟨hz, hsum⟩
      refine ⟨_, hz, ?_⟩
      rw [hκ]
      exact Prod.ext rfl (Prod.ext rfl ((hv _).trans (funext fun _ => hsum.symm)))
  have hmem : κ e ∈ Total.toAmbient '' σ.M := by
    have : e ∈ κ ⁻¹' (Total.toAmbient '' σ.M) := hset.symm ▸ he
    exact this
  have hpt : κ e = (atVertex e.1.1).toAmbient := by
    rw [hκ]
    exact Prod.ext rfl (Prod.ext rfl ((hv _).trans (funext fun _ => he.2.symm)).symm)
  obtain ⟨-, d, F, hd, hF, hmaps, -⟩ := σ.submersion _ he.1
  rw [← hpt] at hF hmaps
  have hfd : ∀ u, fderiv ℝ (F ∘ κ) e u = fderiv ℝ F (κ e) (κ u) := fun u => by
    rw [fderiv_comp e (hF.1.differentiable (by simp) _) κ.differentiableAt, κ.fderiv]
    rfl
  refine ⟨d, F ∘ κ, ?_, hset ▸ hF.comp_contDiff κ.contDiff fun a => ?_, fun u => ?_⟩
  · simp [Module.finrank_prod] at hd ⊢
    omega
  · obtain ⟨b, hb⟩ := hF.2.1 a
    obtain ⟨z, hz⟩ := hsurj b
    exact ⟨z, by rw [κ.fderiv, hz, hb]⟩
  · have hT : ∀ b, b ∈ tangentSpace (Total.toAmbient '' σ.M) (atVertex e.1.1).toAmbient ↔
        fderiv ℝ F (κ e) b = 0 := fun b => by
      rw [← hpt, tangentSpace_eq_ker hF hmem]
      exact LinearMap.mem_ker
    rw [hfd, ← hT]
    constructor
    · intro hu
      have h₀ := hmaps _ ((hT _).1 hu)
      have h0 : ∑ i, u.2 i = 0 := by
        simpa [simplexDirection, simplexProj, hκ] using h₀
      refine ⟨?_, h0⟩
      show (u.1.1.1, u.1.1.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace _ _
      convert hu using 1
      rw [hκ, h0]
      rfl
    · rintro ⟨hu, h0⟩
      rw [hκ, h0]
      exact hu

variable {P k c σ w}

/-- A point of the manifold is the image of its parameters. -/
theorem embedding_param {x : Total (r + 1) (n + 1) l} (hx : x ∈ P.manifold k c σ w J J') :
    P.embedding k c w (P.param k w x) = x.toAmbient := by
  simp only [embedding, param, BdryChart.ambientTime_val, hx.2.2]
  rfl

/-- The parameters of a point of the manifold are over the manifold. -/
theorem param_mem {x : Total (r + 1) (n + 1) l} (hx : x ∈ P.manifold k c σ w J J') :
    P.param k w x ∈ params σ :=
  ⟨hx.2.1, x.2.2.2⟩

/-- Near the parameters of a point the embedding maps the parameters over the manifold into the
pushed manifold, and near the point it maps onto it. -/
theorem eventually_image {x : Total (r + 1) (n + 1) l} (hx : x ∈ P.manifold k c σ w J J') :
    (∀ᶠ z in 𝓝 (P.param k w x), z ∈ params σ →
      P.embedding k c w z ∈ Total.toAmbient '' P.manifold k c σ w J J') ∧
    ∀ W ∈ 𝓝 (P.param k w x), ∀ᶠ y in 𝓝 (P.embedding k c w (P.param k w x)),
      y ∈ Total.toAmbient '' P.manifold k c σ w J J' →
        y ∈ P.embedding k c w '' (params σ ∩ W) := by
  obtain ⟨U, hUo, hU⟩ := exists_isOpen_ambient_box (r + 1) (BdryChart.moving J J' w)
  refine ⟨?_, fun W hW => ?_⟩
  · have hxU : P.embedding k c w (P.param k w x) ∈ U := by
      rw [embedding_param hx]
      exact (hU x).2 (BdryChart.mem_boxFamily_moving.2 hx.1)
    filter_upwards [(P.contDiff_embedding k c w).continuous.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds hxU)] with z hz hzp
    let q := P.pos k c (BdryChart.ambientTime w z.2, z.1)
    let y : Total (r + 1) (n + 1) l := (q.1, q.2, ⟨z.2, hzp.2⟩)
    have hτ : ExtSimplex.stepTime w y.2.2 = BdryChart.ambientTime w z.2 :=
      (BdryChart.ambientTime_val w y.2.2).symm
    have hc : P.coord k (ExtSimplex.stepTime w y.2.2, y.1, y.2.1) = z.1 := by
      rw [hτ]
      exact P.coord_pos k c (BdryChart.ambientTime w z.2, z.1)
    refine ⟨y, ⟨BdryChart.mem_boxFamily_moving.1 ((hU y).1 hz), ?_, ?_⟩, rfl⟩
    · rw [hc]
      exact hzp.1
    · rw [hc, hτ]
  · let ρ : Ambient (r + 1) (n + 1) l →
        (((Fin r → ℝ) × (Fin n → ℝ)) × ℝ) × (Fin (l + 1) → ℝ) :=
      fun a => (P.coord k (BdryChart.ambientTime w a.2.2, a.1, a.2.1), a.2.2)
    have hρ : Continuous ρ :=
      ((P.contDiff_coord k).continuous.comp (((BdryChart.contDiff_ambientTime w).continuous.comp
        (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)
    have hρy : ∀ y : Total (r + 1) (n + 1) l, ρ y.toAmbient = P.param k w y := fun y => by
      simp only [ρ, param, Total.toAmbient, BdryChart.ambientTime_val]
    have hρx : ρ (P.embedding k c w (P.param k w x)) = P.param k w x := by
      rw [embedding_param hx, hρy]
    filter_upwards [hρ.continuousAt.preimage_mem_nhds (hρx.symm ▸ hW)] with y hyW
    rintro ⟨z, hz, rfl⟩
    exact ⟨P.param k w z, ⟨param_mem hz, hρy z ▸ hyW⟩, embedding_param hz⟩

/-- The vertical space of the pushed manifold is the image of that of the manifold and of the
new direction. -/
theorem mem_verticalSpace_manifold {x : Total (r + 1) (n + 1) l}
    (hx : x ∈ P.manifold k c σ w J J') (u : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    u ∈ verticalSpace (P.manifold k c σ w J J') x ↔
      ∃ v ∈ verticalSpace σ.M (atVertex (P.param k w x).1.1), ∃ b,
        P.deriv k c (ExtSimplex.stepTime w x.2.2, (P.param k w x).1) (v, b) = u := by
  obtain ⟨d, F, -, hF, hker⟩ := exists_isLocalEquation_params σ (param_mem hx)
  obtain ⟨h1, h2⟩ := eventually_image hx
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' P.manifold k c σ w J J') x.toAmbient ↔ _
  rw [← embedding_param hx, tangentSpace_image hF (param_mem hx) (P.contDiff_embedding k c w)
    (P.fderiv_embedding_injective k c w _) h1 h2, tangentSpace_eq_ker hF (param_mem hx),
    Submodule.mem_map]
  have hτ : BdryChart.ambientTime w (P.param k w x).2 = ExtSimplex.stepTime w x.2.2 :=
    BdryChart.ambientTime_val w _
  constructor
  · rintro ⟨⟨v, t⟩, hv, he⟩
    have ht : t = 0 := by
      rw [ContinuousLinearMap.coe_coe, fderiv_embedding] at he
      exact congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.2) he
    subst ht
    rw [ContinuousLinearMap.coe_coe, fderiv_embedding_vertical, hτ] at he
    exact ⟨v.1, ((hker _).1 (LinearMap.mem_ker.1 hv)).1, v.2,
      Prod.ext (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.1) he)
        (congrArg (fun a : Ambient (r + 1) (n + 1) l => a.2.1) he)⟩
  · rintro ⟨v, hv, b, rfl⟩
    refine ⟨((v, b), 0), LinearMap.mem_ker.2 ((hker _).2 ⟨hv, by simp⟩), ?_⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_embedding_vertical, hτ]

/-- Submersivity of a projection on the pushed manifold, from the parameters. -/
theorem isSubmersiveOnAt_manifold {x : Total (r + 1) (n + 1) l}
    (hx : x ∈ P.manifold k c σ w J J') {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : Ambient (r + 1) (n + 1) l →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hmaps : ∀ u, ∑ i, u.2 i = 0 → p (fderiv ℝ (P.embedding k c w) (P.param k w x) u) ∈ T)
    (hsurj : ∀ t ∈ T, ∃ u, (u.1.1 ∈ verticalSpace σ.M (atVertex (P.param k w x).1.1) ∧
      ∑ i, u.2 i = 0) ∧ p (fderiv ℝ (P.embedding k c w) (P.param k w x) u) = t) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' P.manifold k c σ w J J') p T x.toAmbient := by
  obtain ⟨d, F, hd, hF, hker⟩ := exists_isLocalEquation_params σ (param_mem hx)
  obtain ⟨h1, h2⟩ := eventually_image hx
  rw [← embedding_param hx]
  refine IsSubmersiveOnAt.image
    (p := p ∘ₗ (fderiv ℝ (P.embedding k c w) (P.param k w x)).toLinearMap)
    ⟨param_mem hx, d, F, hd, hF, fun u hu => hmaps u ((hker u).1 hu).2, fun t ht => ?_⟩
    (P.contDiff_embedding k c w) (P.fderiv_embedding_injective k c w _) h1 h2 fun _ => rfl
  obtain ⟨u, hu, hpu⟩ := hsurj t ht
  exact ⟨u, (hker u).2 hu, hpu⟩

/-- The pushed manifold is bounded in `ℝ^(r+1)`. -/
theorem isBounded_fst_manifold (h : P.IsCell k c σ T J J') :
    Bornology.IsBounded (Prod.fst '' P.manifold k c σ w J J') := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  let A := |(J k).a 0 (ExtSimplex.vertex 0)| + |(J' k).a 0 (ExtSimplex.vertex 0)| +
    (|(J k).b (Fin.last _) (ExtSimplex.vertex 0)| +
      |(J' k).b (Fin.last _) (ExtSimplex.vertex 0)|)
  refine isBounded_iff_forall_norm_le.2 ⟨|R| + (A + |c| + |C|), ?_⟩
  rintro _ ⟨x, ⟨hbox, hy, heq⟩, rfl⟩
  set τ := ExtSimplex.stepTime w x.2.2
  obtain ⟨⟨y, a⟩, hq⟩ : ∃ q, P.coord k (τ, x.1, x.2.1) = q := ⟨_, rfl⟩
  rw [hq] at hy heq
  have hA : 0 ≤ A + |c| + |C| := by positivity
  have hy' : ‖y.1‖ ≤ R := hR _ ⟨_, hy, rfl⟩
  obtain ⟨hτ₀, hτ₁⟩ : τ ∈ Set.Icc (0 : ℝ) 1 := BdryChart.stepTime_mem_Icc x.2.2
  have ha : |a| ≤ A := by
    have hak : x.2.1 k = a := congrArg Prod.snd hq
    obtain ⟨h₁, h₂⟩ := hbox k
    rw [hak] at h₁ h₂
    simp only [BdryChart.intA, BdryChart.intB] at h₁ h₂
    have e : ∀ u v : ℝ, |(1 - τ) * u + τ * v| ≤ |u| + |v| := fun u v => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      · exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine abs_le.2 ⟨?_, ?_⟩
    · have := (abs_le.1 (e ((J k).a 0 (ExtSimplex.vertex 0))
        ((J' k).a 0 (ExtSimplex.vertex 0)))).1
      simp only [A]
      linarith [abs_nonneg ((J k).b (Fin.last _) (ExtSimplex.vertex 0)),
        abs_nonneg ((J' k).b (Fin.last _) (ExtSimplex.vertex 0))]
    · have := (abs_le.1 (e ((J k).b (Fin.last _) (ExtSimplex.vertex 0))
        ((J' k).b (Fin.last _) (ExtSimplex.vertex 0)))).2
      simp only [A]
      linarith [abs_nonneg ((J k).a 0 (ExtSimplex.vertex 0)),
        abs_nonneg ((J' k).a 0 (ExtSimplex.vertex 0))]
  rw [← show (P.pos k c (τ, y, a)).1 = x.1 from congrArg Prod.fst heq]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [pos, Fin.cons_zero, Real.norm_eq_abs]
    have := abs_add_le (a - c) (τ * P.height y)
    have := abs_sub a c
    have : |τ * P.height y| ≤ |C| := by
      rw [abs_mul, abs_of_nonneg hτ₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ₁).trans ((hC y hy).trans (le_abs_self C))
    linarith [abs_nonneg R]
  | succ i =>
    simp only [pos, Fin.cons_succ]
    exact (norm_le_pi_norm y.1 i).trans ((hy'.trans (le_abs_self R)).trans
      (le_add_of_nonneg_right hA))

/-- The pushed manifold is closed over the box. -/
theorem mem_manifold_of_mem_closure (h : P.IsCell k c σ T J J')
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) {x : Total (r + 1) (n + 1) l}
    (hx : x ∈ closure (P.manifold k c σ w J J'))
    (hbox : x.2 ∈ boxFamily (BdryChart.moving J J' w)) : x ∈ P.manifold k c σ w J J' := by
  have hbox' := BdryChart.mem_boxFamily_moving.1 hbox
  have hτ : Continuous fun y : Total (r + 1) (n + 1) l => ExtSimplex.stepTime w y.2.2 := by
    simp only [← BdryChart.ambientTime_val]
    exact (BdryChart.contDiff_ambientTime w).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hy : Continuous fun y : Total (r + 1) (n + 1) l => (y.1, y.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc := (P.contDiff_coord k).continuous.comp (hτ.prodMk hy)
  have heq := (isClosed_eq ((P.contDiff_pos k c).continuous.comp (hτ.prodMk hc)) hy)
    |>.closure_subset_iff.2 (fun _ hz => hz.2.2) hx
  have hcl : atVertex (P.coord k (ExtSimplex.stepTime w x.2.2, x.1, x.2.1)).1 ∈ closure σ.M :=
    map_mem_closure (f := fun y : Total (r + 1) (n + 1) l =>
        atVertex (P.coord k (ExtSimplex.stepTime w y.2.2, y.1, y.2.1)).1)
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).comp
        (continuous_fst.comp hc)) hx fun _ hz => hz.2.1
  refine ⟨hbox', σ.isClosed _ hcl (h.over_box _ (hw x.2.2) _ hcl
    (P.coord k (ExtSimplex.stepTime w x.2.2, x.1, x.2.1)).2 ?_), heq⟩
  exact (congrArg Prod.snd heq :).symm ▸ hbox'

/-- The pushed manifold as a simplex of embedded bordisms. -/
def manifoldSimplex (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) :
    PBordSimplex (r + 1) (n + 1) (n + 1) kk l where
  I := BdryChart.moving J J' w
  M := P.manifold k c σ w J J'
  subset_box _ hx := BdryChart.mem_boxFamily_moving.2 hx.1
  isBounded := isBounded_fst_manifold h
  isClosed _ hx hbox := mem_manifold_of_mem_closure h hw hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_manifold h)
      (fun _ hx hbox => mem_manifold_of_mem_closure h hw hx hbox) hK hKc
  submersion x hx := isSubmersiveOnAt_manifold hx _ _
    (fun u hu => by
      rw [mem_simplexDirection, fderiv_embedding]
      exact hu)
    fun t ht => ⟨(((0, 0), 0), t), ⟨Submodule.zero_mem _, (mem_simplexDirection _).1 ht⟩, by
      rw [fderiv_embedding]
      rfl⟩
  cut_submersive i j x hx h₁ h₂ := isSubmersiveOnAt_manifold hx _ _
    (fun u hu => ⟨trivial, (mem_simplexDirection _).2 (by
      rw [fderiv_embedding]
      exact hu)⟩)
    fun t ht => by
      have hτ : BdryChart.ambientTime w (P.param k w x).2 = ExtSimplex.stepTime w x.2.2 :=
        BdryChart.ambientTime_val w _
      have heq : (P.pos k c (ExtSimplex.stepTime w x.2.2, (P.param k w x).1)).2 = x.2.1 :=
        congrArg Prod.snd hx.2.2
      rw [BdryChart.moving_a, ← heq] at h₁
      rw [BdryChart.moving_b, ← heq] at h₂
      let u : Fin (n + 1) → ℝ :=
        (fderiv ℝ (P.embedding k c w) (P.param k w x) (((0, 0), 0), t.2)).2.1
      obtain ⟨v, hv, b, hb⟩ := h.cut i j _ (hw x.2.2) _ hx.2.1 _
        (heq.symm ▸ hx.1) h₁ h₂ fun m => (if hm : i ≤ m then t.1 ⟨m, hm⟩ else 0) - u m
      refine ⟨((v, b), 0) + (((0, 0), 0), t.2), ⟨?_, ?_⟩, ?_⟩
      · show v + 0 ∈ _
        rw [add_zero]
        exact hv
      · simpa using (mem_simplexDirection _).1 ht.2
      rw [map_add, map_add, fderiv_embedding_vertical]
      refine Prod.ext (funext fun m => ?_) ?_
      · show (P.deriv k c (BdryChart.ambientTime w (P.param k w x).2, (P.param k w x).1)
            (v, b)).2 m.1 + u m.1 = t.1 m
        rw [hτ]
        refine (congrArg (· + u m.1) (hb m.1 m.2)).trans ?_
        rw [dif_pos m.2, sub_add_cancel]
      · show (0 : Fin (l + 1) → ℝ) +
          (fderiv ℝ (P.embedding k c w) (P.param k w x) (((0, 0), 0), t.2)).2.2 = t.2
        rw [fderiv_embedding, zero_add]

variable (P k c σ)

/-- The graph of the pushed product over moving intervals: over a point of the manifold the
combinations of the pushed frame. -/
def graph (w : Fin (l + 1) → ℝ) (J J' : ∀ i, IntSimplex (kk i) 0) : Set (FrGraph n (n + 1) l) :=
  {z | z.1.1.2.1 ∈ BdryChart.box J J' (ExtSimplex.stepTime w z.1.1.2.2) ∧
    ∃ (y : σ.M) (a : ℝ),
      (z.1.1.1, z.1.1.2.1) = extendZeroProd (r + 1) (n + 1)
          (P.pos k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a)) ∧
        z.1.2 = extendZeroProd (r + 1) (n + 1) (∑ i, frameCoord z i •
          P.frame k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a) (Fold.frame σ y) i)}

variable {P k c σ}

/-- The pushed manifold has a framing whose graph is that of the pushed product. -/
theorem exists_strSimplex (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) (n + 1) kk l,
      ρ.I = BdryChart.moving J J' w ∧ ρ.graphInf = P.graph k c σ w J J' := by
  let pt : (manifoldSimplex h w hw).M → σ.M := fun x => ⟨_, x.2.2.1⟩
  let L : (manifoldSimplex h w hw).M → Fin (n + 1) →
      (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun x =>
    P.frame k c (ExtSimplex.stepTime w x.1.2.2, (P.param k w x.1).1) (Fold.frame σ (pt x))
  have hτ : Continuous fun s : ExtSimplex l => ExtSimplex.stepTime w s := by
    simp only [← BdryChart.ambientTime_val]
    exact (BdryChart.contDiff_ambientTime w).continuous.comp continuous_subtype_val
  have hτ' : Continuous fun x : (manifoldSimplex h w hw).M => ExtSimplex.stepTime w x.1.2.2 :=
    hτ.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hprm : Continuous fun x : (manifoldSimplex h w hw).M => (P.param k w x.1).1 :=
    (P.contDiff_coord k).continuous.comp
      (hτ'.prodMk ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
  have hpt : Continuous pt := ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).comp
    (continuous_fst.comp hprm)).subtype_mk _
  have hv : Continuous fun x => Fold.frame σ (pt x) := (continuous_frame σ).comp hpt
  have hD : Continuous fun x : (manifoldSimplex h w hw).M =>
      P.deriv k c (ExtSimplex.stepTime w x.1.2.2, (P.param k w x.1).1) :=
    (((P.contDiff_pos k c).continuous_fderiv (by simp)).clm_comp continuous_const).comp
      (hτ'.prodMk hprm)
  have hDR : Continuous fun x : (manifoldSimplex h w hw).M =>
      fderiv ℝ P.height (P.param k w x.1).1.1 :=
    (P.contDiff_height.continuous_fderiv (by simp)).comp (continuous_fst.comp hprm)
  have hL : Continuous L := by
    refine continuous_pi fun i => hD.clm_apply ?_
    cases i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact continuous_const
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact ((continuous_apply i).comp hv).prodMk
        ((hτ'.mul (hDR.clm_apply ((continuous_apply i).comp hv))).neg)
  have hmem : ∀ (x : (manifoldSimplex h w hw).M) i,
      L x i ∈ verticalSpace (P.manifold k c σ w J J') x.1 := fun x i => by
    refine (mem_verticalSpace_manifold x.2 _).2 ?_
    cases i using Fin.lastCases with
    | last => exact ⟨0, Submodule.zero_mem _, 1, by simp [L, frame]⟩
    | cast i => exact ⟨_, Fold.frame_mem σ (pt x) i, _, by simp [L, frame]; rfl⟩
  obtain ⟨ρ, hρ, hG⟩ := exists_strSimplex_frame (manifoldSimplex h w hw) L hL hmem
    fun x => P.linearIndependent_frame k c _ (Fold.linearIndependent_frame σ _)
  refine ⟨ρ, by rw [hρ]; rfl, hG.trans ?_⟩
  ext z
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h₃ : z.1.1.2 = x.1.2 := congrArg Prod.snd h₁
    refine ⟨h₃ ▸ x.2.1, pt x, (P.param k w x.1).1.2, ?_, ?_⟩
    · rw [h₁]
      change _ = extendZeroProd (r + 1) (n + 1) (P.pos k c (ExtSimplex.stepTime w x.1.2.2,
        P.coord k (ExtSimplex.stepTime w x.1.2.2, x.1.1, x.1.2.1)))
      rw [x.2.2.2]
      rfl
    · rw [h₃]
      exact h₂
  · rintro ⟨hbox, ⟨y, hy⟩, a, h₁, h₂⟩
    let τ := ExtSimplex.stepTime w z.1.1.2.2
    let q := P.pos k c (τ, (y.1, y.2.1), a)
    have ht : q.2 = z.1.1.2.1 := (congrArg Prod.snd h₁).symm
    let x : Total (r + 1) (n + 1) l := (q.1, z.1.1.2)
    have hc : P.coord k (τ, x.1, x.2.1) = ((y.1, y.2.1), a) := by
      show P.coord k (τ, q.1, z.1.1.2.1) = _
      rw [← ht]
      exact P.coord_pos k c (τ, (y.1, y.2.1), a)
    have hx : x ∈ P.manifold k c σ w J J' := by
      refine ⟨hbox, ?_, ?_⟩
      · show atVertex (P.coord k (τ, x.1, x.2.1)).1 ∈ σ.M
        rw [hc, atVertex_fst]
        exact hy
      · show P.pos k c (τ, P.coord k (τ, x.1, x.2.1)) = _
        rw [hc]
        exact Prod.ext rfl ht
    refine ⟨⟨x, hx⟩, Prod.ext (congrArg Prod.fst h₁ :) rfl, h₂.trans ?_⟩
    refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_)
    show _ = P.frame k c (τ, P.coord k (τ, x.1, x.2.1))
      (Fold.frame σ (⟨atVertex (P.coord k (τ, x.1, x.2.1)).1, hx.2.1⟩ : σ.M)) i
    have hpt' : (⟨atVertex (P.coord k (τ, x.1, x.2.1)).1, hx.2.1⟩ : σ.M) = ⟨y, hy⟩ :=
      Subtype.ext (show atVertex _ = y by rw [hc]; exact atVertex_fst y)
    rw [hpt', hc]

end Push

end HigherFusion
