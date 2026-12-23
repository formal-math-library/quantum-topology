import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.Topology.SimplexBall.Basic
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Cover
import Canon.Published2.NConnected
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Spaces in which small spheres can be filled

The proofs on bounded cochains say that a space has fillings when every map of the boundary of a
standard simplex of dimension one, two or three extends to the simplex.  For a space with a point
this means that the space is `2`-connected.
-/

noncomputable section

open Set Topology SingularSubdivision unitInterval
open scoped Topology.Homotopy

namespace Published2.Links.SingularHomology

/-- The prism over the cube of dimension `k` is homeomorphic to the standard simplex of dimension
`k + 1`, with its boundary going to the boundary. -/
theorem exists_homeomorph_prism (k : ℕ) : ∃ d : I × (Fin k → I) ≃ₜ Splx (k + 1),
    ∀ q, (∃ a, (d q).1 a = 0) ↔ q.1 = 0 ∨ q.1 = 1 ∨ q.2 ∈ Cube.boundary (Fin k) := by
  let K : Set (ℝ × (Fin k → ℝ)) := Icc 0 1 ×ˢ univ.pi fun _ => Icc 0 1
  have hint : interior K = Ioo 0 1 ×ˢ univ.pi fun _ => Ioo 0 1 := by
    rw [interior_prod_eq, interior_pi_set finite_univ]
    simp only [interior_Icc]
  have hcpt : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let L : (ℝ × (Fin k → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
  have hne : (interior (L '' K)).Nonempty := by
    have h0 : (interior K).Nonempty :=
      ⟨(1 / 2, fun _ => 1 / 2), hint ▸ ⟨by norm_num, fun _ _ => by norm_num⟩⟩
    exact (h0.image L).mono (L.toHomeomorph.image_interior K).subset
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_eq
    (((convex_Icc 0 1).prod (convex_pi fun _ _ => convex_Icc 0 1)).linear_image
      (L : (ℝ × (Fin k → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))) hne
    ((hcpt.image L.continuous).isVonNBounded ℝ) (SimplexBall.convex_solid (n := k + 1))
    SimplexBall.interior_solid_nonempty ((stdSimplex.isCompact_solid _).isVonNBounded ℝ)
  let T : (ℝ × (Fin k → ℝ)) ≃ₜ EuclideanSpace ℝ (Fin (k + 1)) := L.toHomeomorph.trans h
  have hTK : T '' K = SimplexBall.solid (k + 1) := by
    rw [SimplexBall.isClosed_solid.closure_eq] at hcl
    rw [← hcl]
    refine Eq.trans ?_ (congrArg (h '' ·) (hcpt.image L.continuous).isClosed.closure_eq.symm)
    rw [← Set.image_comp]
    rfl
  have hTF : T '' frontier K = frontier (SimplexBall.solid (k + 1)) := by
    rw [← hfr]
    refine Eq.trans ?_ (congrArg (h '' ·) (L.toHomeomorph.image_frontier K))
    rw [← Set.image_comp]
    rfl
  let e : I × (Fin k → I) ≃ₜ K :=
    { toFun := fun q => ⟨(q.1, fun i => q.2 i), q.1.2, fun i _ => (q.2 i).2⟩
      invFun := fun z => (⟨z.1.1, z.2.1⟩, fun i => ⟨z.1.2 i, z.2.2 i trivial⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let d := e.trans ((T.image K).trans ((Homeomorph.setCongr hTK).trans
    (stdSimplex.homeomorphSolid (k + 1)).symm))
  refine ⟨d, fun q => ?_⟩
  rw [← stdSimplex.tail_mem_frontier_iff, ← stdSimplex.coe_homeomorphSolid]
  have hd : (stdSimplex.homeomorphSolid (k + 1) (d q) : EuclideanSpace ℝ (Fin (k + 1))) =
      T (e q) := congrArg Subtype.val ((stdSimplex.homeomorphSolid (k + 1)).apply_symm_apply _)
  rw [hd, ← hTF, T.injective.mem_set_image, hcpt.isClosed.frontier_eq, hint]
  have hI : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ t ≠ 0 ∧ t ≠ 1 := fun t => by
    rw [mem_Ioo, ← unitInterval.pos_iff_ne_zero, ← unitInterval.lt_one_iff_ne_one]
    rfl
  have hmem : (e q : ℝ × (Fin k → ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ univ.pi (fun _ => Ioo (0 : ℝ) 1) ↔
      (q.1 ≠ 0 ∧ q.1 ≠ 1) ∧ ∀ i, q.2 i ≠ 0 ∧ q.2 i ≠ 1 :=
    mem_prod.trans (and_congr (hI q.1) (mem_univ_pi.trans (forall_congr' fun i => hI (q.2 i))))
  rw [mem_sdiff, hmem, and_iff_right (e q).2]
  constructor
  · intro h
    by_contra! h'
    exact h ⟨⟨h'.1, h'.2.1⟩, fun i => ⟨fun hi => h'.2.2 ⟨i, .inl hi⟩, fun hi => h'.2.2 ⟨i, .inr hi⟩⟩⟩
  · rintro (h | h | ⟨i, h | h⟩) ⟨h1, h2⟩
    exacts [h1.1 h, h1.2 h, (h2 i).1 h, (h2 i).2 h]

/-- The boundary of the cube is closed. -/
private theorem isClosed_cubeBoundary (k : ℕ) : IsClosed (Cube.boundary (Fin k)) := by
  have : Cube.boundary (Fin k) = ⋃ i, {y : Fin k → I | y i = 0 ∨ y i = 1} := by
    ext y
    simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

variable {E : Type*} [TopologicalSpace E]

/-- In a space with fillings, the homotopy groups of degree at most two are trivial. -/
theorem subsingleton_homotopyGroup (hE : HasFillings E) {k : ℕ} (hk : k < 3) (x : E) :
    Subsingleton (π_ k E x) := by
  suffices h : ∀ p : GenLoop (Fin k) E x, GenLoop.Homotopic p GenLoop.const by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    exact Quotient.sound ((h a).trans (h b).symm)
  intro p
  obtain ⟨d, hd⟩ := exists_homeomorph_prism k
  -- the loop at the bottom of the prism, and the point `x` on the rest of its boundary
  classical
  let g : I × (Fin k → I) → E := fun q => if q.1 = 0 then p q.2 else x
  let B : Set (I × (Fin k → I)) := {q | q.1 = 0} ∪ {q | q.1 = 1 ∨ q.2 ∈ Cube.boundary (Fin k)}
  have hg1 : ∀ q : I × (Fin k → I), q.1 = 1 ∨ q.2 ∈ Cube.boundary (Fin k) → g q = x := by
    intro q hq
    by_cases h : q.1 = 0
    · exact (if_pos h).trans (p.2 _ (hq.resolve_left (h ▸ zero_ne_one)))
    · exact if_neg h
  have hgB : ContinuousOn g B := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq continuous_fst continuous_const) ?_
    · exact (p.1.continuous.comp continuous_snd).continuousOn.congr fun q hq => if_pos hq
    · exact continuousOn_const.congr hg1
    · exact (isClosed_eq continuous_fst continuous_const).union
        ((isClosed_cubeBoundary k).preimage continuous_snd)
  let f : C({y : Splx (k + 1) | ∃ a, y.1 a = 0}, E) :=
    ⟨fun y => g (d.symm y), hgB.comp_continuous (d.symm.continuous.comp continuous_subtype_val)
      fun y => (hd _).1 (by rw [d.apply_symm_apply]; exact y.2)⟩
  obtain ⟨F, hF⟩ := hE k hk f
  have hval : ∀ q ∈ B, F (d q) = g q := fun q hq =>
    (hF ⟨d q, (hd q).2 hq⟩).trans (congrArg g (d.symm_apply_apply q))
  refine ⟨⟨⟨F.comp ⟨d, d.continuous⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · exact (hval (0, y) (.inl rfl)).trans (if_pos rfl)
  · exact (hval (1, y) (.inr (.inl rfl))).trans (hg1 (1, y) (.inl rfl))
  · exact (hval (t, y) (.inr (.inr hy))).trans ((hg1 (t, y) (.inr hy)).trans (p.2 y hy).symm)

/-- The cube can be stretched over itself, with a collar of its boundary going to the boundary; the
function `e` is the height in the collar. -/
private theorem exists_cube_stretch (k : ℕ) :
    ∃ (c : I × (Fin k → I) → (Fin k → I)) (e : (Fin k → I) → ℝ),
      Continuous c ∧ Continuous e ∧ (∀ t, c (0, t) = t) ∧
      (∀ s, ∀ t ∈ Cube.boundary (Fin k), c (s, t) ∈ Cube.boundary (Fin k)) ∧
      (∀ t, e t = 1 ∨ c (1, t) ∈ Cube.boundary (Fin k)) ∧
      ∀ t ∈ Cube.boundary (Fin k), e t = 0 := by
  let A : Set (Fin k → I) := univ.pi fun _ => (Subtype.val : I → ℝ) ⁻¹' Icc (1 / 3 : ℝ) (2 / 3)
  have hA : IsClosed A := isClosed_set_pi fun _ _ => isClosed_Icc.preimage continuous_subtype_val
  have hdis : Disjoint (Cube.boundary (Fin k)) A := by
    refine Set.disjoint_left.2 ?_
    rintro t ⟨i, hi⟩ ht
    obtain ⟨h1, h2⟩ : (t i : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := ht i trivial
    rcases hi with hi | hi
    · have h0 : (t i : ℝ) = 0 := by simp [hi]
      linarith
    · have h0 : (t i : ℝ) = 1 := by simp [hi]
      linarith
  obtain ⟨e, he0, he1, -⟩ :=
    exists_continuous_zero_one_of_isClosed (isClosed_cubeBoundary k) hA hdis
  refine ⟨fun z i => projIcc (0 : ℝ) 1 zero_le_one
    ((1 + 2 * (z.1 : ℝ)) * (z.2 i : ℝ) - (z.1 : ℝ)), e, continuous_pi fun i => ?_, e.continuous,
    fun t => funext fun i => ?_, fun s t ht => ?_, fun t => ?_, fun t ht => he0 ht⟩
  · have h : Continuous fun z : I × (Fin k → I) =>
        (1 + 2 * (z.1 : ℝ)) * (z.2 i : ℝ) - (z.1 : ℝ) := by fun_prop
    exact continuous_projIcc.comp h
  · have h : (1 + 2 * ((0 : I) : ℝ)) * (t i : ℝ) - ((0 : I) : ℝ) = (t i : ℝ) := by simp
    exact (congrArg (projIcc (0 : ℝ) 1 zero_le_one) h).trans (projIcc_val zero_le_one (t i))
  · have hs : 0 ≤ (s : ℝ) := s.2.1
    obtain ⟨i, hi | hi⟩ := ht
    · have h0 : (t i : ℝ) = 0 := by simp [hi]
      have h : (1 + 2 * (s : ℝ)) * (t i : ℝ) - (s : ℝ) ≤ 0 := by
        rw [h0]
        linarith
      exact ⟨i, .inl (projIcc_of_le_left zero_le_one h)⟩
    · have h0 : (t i : ℝ) = 1 := by simp [hi]
      have h : 1 ≤ (1 + 2 * (s : ℝ)) * (t i : ℝ) - (s : ℝ) := by
        rw [h0]
        linarith
      exact ⟨i, .inr (projIcc_of_right_le zero_le_one h)⟩
  · by_cases h : t ∈ A
    · exact .inl (he1 h)
    · right
      by_contra hb
      have e1 : ((1 : I) : ℝ) = 1 := rfl
      have key : ∀ i, (t i : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
        intro i
        constructor
        · by_contra h'
          have h2 := not_le.1 h'
          have h3 : (1 + 2 * ((1 : I) : ℝ)) * (t i : ℝ) - ((1 : I) : ℝ) ≤ 0 := by
            rw [e1]
            linarith
          exact hb ⟨i, .inl (projIcc_of_le_left zero_le_one h3)⟩
        · by_contra h'
          have h2 := not_le.1 h'
          have h3 : 1 ≤ (1 + 2 * ((1 : I) : ℝ)) * (t i : ℝ) - ((1 : I) : ℝ) := by
            rw [e1]
            linarith
          exact hb ⟨i, .inr (projIcc_of_right_le zero_le_one h3)⟩
      exact h fun i _ => key i

/-- A map and a path glue along a closed set. -/
private theorem exists_glue_path {Z : Type*} [TopologicalSpace Z] {T : Set Z} (hT : IsClosed T)
    {e : Z → ℝ} (he : Continuous e) {f : Z → E} (hf : Continuous f) {α : ℝ → E}
    (hα : Continuous α) (h : ∀ z, e z = 1 ∨ z ∈ T) (hfα : ∀ z ∈ T, f z = α 1) :
    ∃ g : C(Z, E), (∀ z, e z = 1 → g z = f z) ∧ ∀ z ∈ T, g z = α (e z) := by
  classical
  let g : Z → E := fun z => if e z = 1 then f z else α (e z)
  have h1 : ∀ z ∈ {z | e z = 1}, g z = f z := fun z hz => if_pos hz
  have h2 : ∀ z ∈ T, g z = α (e z) := fun z hz => by
    by_cases hz1 : e z = 1
    · exact (h1 z hz1).trans ((hfα z hz).trans (congrArg α hz1.symm))
    · exact if_neg hz1
  have hg : ContinuousOn g ({z | e z = 1} ∪ T) :=
    ContinuousOn.union_of_isClosed (hf.continuousOn.congr h1)
      ((hα.comp he).continuousOn.congr h2) (isClosed_eq he continuous_const) hT
  have hu : {z | e z = 1} ∪ T = univ := eq_univ_of_forall h
  rw [hu, continuousOn_univ] at hg
  exact ⟨⟨g, hg⟩, h1, h2⟩

/-- A homotopy that is constant on the boundary of the cube is a homotopy relative to it. -/
private theorem homotopicRel_cubeBoundary {k : ℕ} {y : E} {f g : C(Fin k → I, E)}
    (F : C(I × (Fin k → I), E)) (h0 : ∀ t, F (0, t) = f t) (h1 : ∀ t, F (1, t) = g t)
    (hF : ∀ s, ∀ t ∈ Cube.boundary (Fin k), F (s, t) = y) :
    f.HomotopicRel g (Cube.boundary (Fin k)) := by
  refine ⟨⟨⟨F, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact h0 t
  · exact h1 t
  · exact (hF s t ht).trans ((hF 0 t ht).symm.trans (h0 t))

/-- Whether a homotopy group is trivial depends only on the path component of the base point. -/
private theorem subsingleton_homotopyGroup_of_joined {k : ℕ} {x y : E} (hxy : Joined x y)
    (hx : Subsingleton (π_ k E x)) : Subsingleton (π_ k E y) := by
  suffices h : ∀ p : GenLoop (Fin k) E y, GenLoop.Homotopic p GenLoop.const by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ a => ?_
    induction b using Quotient.inductionOn with | _ b => ?_
    exact Quotient.sound ((h a).trans (h b).symm)
  intro p
  obtain ⟨γ⟩ := hxy
  obtain ⟨α, hα, hα0, hα1⟩ : ∃ α : ℝ → E, Continuous α ∧ α 0 = x ∧ α 1 = y :=
    ⟨fun r => γ (projIcc (0 : ℝ) 1 zero_le_one r), γ.continuous.comp continuous_projIcc,
      (congrArg (⇑γ) (projIcc_of_le_left zero_le_one le_rfl)).trans γ.source,
      (congrArg (⇑γ) (projIcc_of_right_le zero_le_one le_rfl)).trans γ.target⟩
  obtain ⟨c, e, hc, he, hc0, hcb, hec, heb⟩ := exists_cube_stretch k
  have hbd := isClosed_cubeBoundary k
  obtain ⟨d, hd, hdc⟩ : ∃ d : (Fin k → I) → (Fin k → I), Continuous d ∧ ∀ t, d t = c (1, t) :=
    ⟨fun t => c (1, t), hc.comp (continuous_const.prodMk continuous_id), fun _ => rfl⟩
  have hdb : ∀ t ∈ Cube.boundary (Fin k), d t ∈ Cube.boundary (Fin k) := fun t ht => by
    rw [hdc]
    exact hcb 1 t ht
  have hed : ∀ t, e t = 1 ∨ d t ∈ Cube.boundary (Fin k) := fun t => by
    rw [hdc]
    exact hec t
  -- the loop at `x` that runs along the path to `y` in the collar
  obtain ⟨q, hq1', hq2'⟩ := exists_glue_path (T := {t | d t ∈ Cube.boundary (Fin k)})
    (f := fun t => p.1 (d t)) (hbd.preimage hd) he (p.1.continuous.comp hd) hα hed
    (fun t ht => (p.2 (d t) ht).trans hα1.symm)
  have hq1 : ∀ t, e t = 1 → q t = p.1 (d t) := hq1'
  have hq2 : ∀ t, d t ∈ Cube.boundary (Fin k) → q t = α (e t) := hq2'
  have hqb : ∀ t ∈ Cube.boundary (Fin k), q t = x := fun t ht =>
    (hq2 t (hdb t ht)).trans ((congrArg α (heb t ht)).trans hα0)
  let a : GenLoop (Fin k) E x := ⟨q, hqb⟩
  have hab : (⟦a⟧ : π_ k E x) = (⟦GenLoop.const⟧ : π_ k E x) := hx.elim _ _
  have hq := Quotient.exact hab
  obtain ⟨⟨⟨F, F0, F1⟩, Fr⟩⟩ : GenLoop.Homotopic a GenLoop.const := hq
  have G0 : ∀ t, F (0, t) = q t := fun t => F0 t
  have G1 : ∀ t, F (1, t) = x := fun t => F1 t
  have Gb : ∀ s, ∀ t ∈ Cube.boundary (Fin k), F (s, t) = x := fun s t ht => by
    have h : F (s, t) = q t := Fr s t ht
    exact h.trans (hqb t ht)
  -- its contraction, with the way back to `y` in the collar
  obtain ⟨K, hK1', hK2'⟩ := exists_glue_path
    (T := {z : I × (Fin k → I) | d z.2 ∈ Cube.boundary (Fin k)})
    (e := fun z => e z.2) (f := fun z => F (z.1, d z.2)) (α := fun r => α (1 - r))
    (hbd.preimage (hd.comp continuous_snd)) (he.comp continuous_snd)
    (F.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd)))
    (hα.comp (continuous_const.sub continuous_id)) (fun z => hed z.2)
    (fun z hz => (Gb z.1 (d z.2) hz).trans (by simp [hα0]))
  have hK1 : ∀ (s : I) t, e t = 1 → K (s, t) = F (s, d t) := fun s t => hK1' (s, t)
  have hK2 : ∀ (s : I) t, d t ∈ Cube.boundary (Fin k) → K (s, t) = α (1 - e t) :=
    fun s t => hK2' (s, t)
  obtain ⟨L, hL1', hL2'⟩ := exists_glue_path
    (T := {z : I × (Fin k → I) | d (d z.2) ∈ Cube.boundary (Fin k)})
    (e := fun z => 1 - (z.1 : ℝ) * (1 - e (d z.2)) * e z.2) (f := fun z => p.1 (d (d z.2)))
    (hbd.preimage (hd.comp (hd.comp continuous_snd)))
    (continuous_const.sub (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (he.comp (hd.comp continuous_snd)))).mul (he.comp continuous_snd)))
    (p.1.continuous.comp (hd.comp (hd.comp continuous_snd))) hα
    (fun z => (hed (d z.2)).imp_left fun h => by simp [h])
    (fun z hz => (p.2 (d (d z.2)) hz).trans hα1.symm)
  have hL1 : ∀ (s : I) t, 1 - (s : ℝ) * (1 - e (d t)) * e t = 1 → L (s, t) = p.1 (d (d t)) :=
    fun s t => hL1' (s, t)
  have hL2 : ∀ (s : I) t, d (d t) ∈ Cube.boundary (Fin k) →
      L (s, t) = α (1 - (s : ℝ) * (1 - e (d t)) * e t) := fun s t => hL2' (s, t)
  let r : C(Fin k → I, E) := ⟨fun t => p.1 (d (d t)), p.1.continuous.comp (hd.comp hd)⟩
  let K₀ : C(Fin k → I, E) := K.comp ⟨fun t => (0, t), by fun_prop⟩
  let K₁ : C(Fin k → I, E) := K.comp ⟨fun t => (1, t), by fun_prop⟩
  have h1 : p.1.HomotopicRel r (Cube.boundary (Fin k)) := by
    refine homotopicRel_cubeBoundary (y := y) ⟨fun z => p.1 (c (z.1, c z)),
      p.1.continuous.comp (hc.comp (continuous_fst.prodMk hc))⟩ (fun t => ?_) (fun t => ?_)
      (fun s t ht => p.2 (c (s, c (s, t))) (hcb s _ (hcb s t ht)))
    · show p.1 (c (0, c (0, t))) = p.1 t
      rw [hc0, hc0]
    · show p.1 (c (1, c (1, t))) = p.1 (d (d t))
      rw [hdc, hdc]
  have h2 : r.HomotopicRel K₀ (Cube.boundary (Fin k)) := by
    refine homotopicRel_cubeBoundary (y := y) L (fun t => hL1 0 t (by simp)) (fun t => ?_)
      (fun s t ht => ?_)
    · show L (1, t) = K (0, t)
      rcases hed t with h | h
      · rcases hed (d t) with h' | h'
        · rw [hK1 0 t h, G0, hq1 _ h', hL1 1 t (by simp [h'])]
        · rw [hK1 0 t h, G0, hq2 _ h', hL2 1 t h', h]
          simp
      · rw [hK2 0 t h, hL2 1 t (hdb _ h), heb _ h]
        simp
    · rw [hL2 s t (hdb _ (hdb _ ht)), heb t ht, mul_zero, sub_zero, hα1]
  have h3 : K₀.HomotopicRel K₁ (Cube.boundary (Fin k)) :=
    homotopicRel_cubeBoundary (y := y) K (fun _ => rfl) (fun _ => rfl) fun s t ht => by
      rw [hK2 s t (hdb _ ht), heb t ht, sub_zero, hα1]
  have h4 : K₁.HomotopicRel (ContinuousMap.const _ y) (Cube.boundary (Fin k)) := by
    refine homotopicRel_cubeBoundary (y := y) ⟨fun z => α (1 - (1 - (z.1 : ℝ)) * e z.2),
      hα.comp (continuous_const.sub ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (he.comp continuous_snd)))⟩
      (fun t => ?_) (fun t => ?_) (fun s t ht => ?_)
    · show α (1 - (1 - ((0 : I) : ℝ)) * e t) = K (1, t)
      rcases hed t with h | h
      · rw [hK1 1 t h, G1, h]
        simp [hα0]
      · rw [hK2 1 t h]
        simp
    · show α (1 - (1 - ((1 : I) : ℝ)) * e t) = y
      simp [hα1]
    · show α (1 - (1 - (s : ℝ)) * e t) = y
      rw [heb t ht, mul_zero, sub_zero, hα1]
  exact ((h1.trans h2).trans h3).trans h4

/-- **Spaces with fillings.**  A space with a point has fillings, `SingularSubdivision.HasFillings`,
exactly when it is `2`-connected. -/
theorem hasFillings_iff [Nonempty E] :
    HasFillings E ↔ NConnected.IsNConnectedSpace 2 E := by
  constructor
  · exact fun hE => ⟨Classical.arbitrary E, fun i hi =>
      subsingleton_homotopyGroup hE (Nat.lt_succ_of_le hi) _⟩
  · rintro ⟨x, hx⟩
    have : PathConnectedSpace E := by
      have := hx 0 zero_le_two
      exact pathConnectedSpace_iff_zerothHomotopy.2
        ⟨⟨⟦x⟧⟩, (HomotopyGroup.pi0EquivZerothHomotopy (X := E) (x := x)).symm.subsingleton⟩
    have hπ : ∀ i < 2, ∀ y : E, Subsingleton (π_ (i + 1) E y) := fun i hi y =>
      subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined x y) (hx _ hi)
    have : SimplyConnectedSpace E := simply_connected_iff_loops_nullhomotopic.2 ⟨this, fun y γ => by
      have := hπ 0 zero_lt_two y
      have : Subsingleton (FundamentalGroup E y) :=
        (HomotopyGroup.pi1EquivFundamentalGroup (X := E) (x := y)).symm.subsingleton
      exact Quotient.exact (this.elim (⟦γ⟧ : Path.Homotopic.Quotient y y) ⟦Path.refl y⟧)⟩
    exact Manifold3.Additivity.hasFillings (hπ 1 one_lt_two)

end Published2.Links.SingularHomology
