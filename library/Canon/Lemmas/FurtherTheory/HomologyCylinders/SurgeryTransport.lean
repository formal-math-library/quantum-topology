/-
Path transports on the result of surgery along a graph clasper.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian
import Canon.Lemmas.FurtherTheory.HomologyCylinders.ThreeNodes

/-!
# Surgery along a graph clasper and nilpotent representations

Let `N` be a result of surgery on a cobordism `M` along a connected graph clasper with two nodes or
more and without disk-leaves.  The representations of the fundamental groupoid of `M` in a group of
nilpotency class two extend to `N` with the same values on the boundary.  With three nodes or more
this holds for class three.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.exists_transport`: a path transport in the complement
  of the cores which is trivial on the parallels extends over the reglued solid tori.
* `FiniteTypeFoundations.Cobordism.IsYkSurgery.exists_transport`,
  `FiniteTypeFoundations.Cobordism.IsYkSurgery.exists_transport_three`.
-/

open Set Metric Topology TopManifold FundamentalGroup Clasper
open scoped Manifold ContDiff unitInterval commutatorElement

noncomputable section

/-- A transport which is trivial round a loop is trivial round the freely homotopic ones. -/
theorem PathTransport.toFun_circleLoop_eq_one {X H : Type*} [TopologicalSpace X] [Group H]
    (τ : PathTransport X H) {f g : C(Circle, X)} (hfg : f.Homotopic g)
    (hf : τ.toFun (circleLoop f) = 1) : τ.toFun (circleLoop g) = 1 := by
  obtain ⟨F⟩ := hfg
  let K : C(I × I, X) := ⟨fun x => F (x.2, Circle.exp (2 * Real.pi * x.1)), by fun_prop⟩
  have h0 : τ.along ⟨fun s => K (s, 0), by fun_prop⟩ = 1 :=
    (τ.along_eq _ (circleLoop f) fun s => F.apply_zero _).trans hf
  have h1 : τ.along ⟨fun s => K (s, 1), by fun_prop⟩ = τ.toFun (circleLoop g) :=
    τ.along_eq _ _ fun s => F.apply_one _
  have h2 : τ.along ⟨fun r => K (1, r), by fun_prop⟩ = τ.along ⟨fun r => K (0, r), by fun_prop⟩ :=
    τ.along_congr fun r => congrArg (fun z => F (r, z)) (by simp)
  have key := τ.along_square K
  rw [h0, h1, h2, one_mul] at key
  exact mul_eq_left.1 key.symm

namespace FiniteTypeFoundations

variable {ι M R : Type} [TopologicalSpace M] [TopologicalSpace R] {H : Type*} [Group H]

/-- **A path transport which is trivial on the parallels extends over the reglued solid tori.** -/
theorem IsTopologicalRegluing.exists_transport [Finite ι] (hR : IsTopologicalManifold 3 R)
    {a : ι → ℝ × ℂ → M} {φ : M → R} {ν : ι → ℝ × ℂ → R} (h : IsTopologicalRegluing a φ ν)
    (hac : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hainj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    {E : Set M} (hE : E = (GraphClasper.tubeCores a)ᶜ) (ρ : PathTransport E H)
    (hρ : ∀ x, ∀ ℓ : C(Circle, E), (∀ z : Circle, (ℓ z : M) = a x ((z : ℂ).arg, 1)) →
      ρ.toFun (circleLoop ℓ) = 1) :
    ∃ t : PathTransport R H, ∀ {p q : E} (γ : Path p q) {x y : R} (γ' : Path x y),
      (∀ s, γ' s = φ (γ s)) → t.toFun γ' = ρ.toFun γ := by
  obtain ⟨hemb, ⟨hc, hinj⟩, hnc, hcov, hglue⟩ := h
  rw [← hE] at hemb hnc hcov
  obtain ⟨d, hd, hdd, hdν, hL, -, -⟩ := exists_tubeFamily hR (fun x => (hc x).1) hinj
  choose b hb using fun x => exists_closedTubeMap (hac x) fun t t' v hv e =>
    (hainj x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, e⟩
  have hoff : ∀ x t (v : ℂ), ‖v‖ ≤ 1 → v ≠ 0 → a x (t, v) ∈ E := by
    intro x t v hv hv0
    rw [hE]
    intro hmem
    obtain ⟨y, s, e⟩ := mem_iUnion.1 hmem
    exact hv0 ((hainj y x _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).1 e).2.1.symm
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  -- the reglued solid tori as tube maps
  let ν' : Fin n → ℝ × ℂ → R := fun i q => d (eqv.symm i) (Circle.exp q.1, Homeomorph.unitBall q.2)
  have hν' : ∀ i s w, ν' i (s, w) = ν (eqv.symm i) (s, (Homeomorph.unitBall w : ℂ)) := fun i s w =>
    hdν _ _ _
  have hν0 : ∀ i s, ν' i (s, 0) = ν (eqv.symm i) (s, 0) := fun i s => by
    rw [hν', Homeomorph.coe_unitBall_apply_zero]
  have htube : ∀ i, IsTubeMap (ν' i) := fun i =>
    { continuous := (hd _).continuous.comp (by fun_prop)
      isOpenMap := (hd _).isOpenMap.comp
        (isLocalHomeomorph_circleExp.isOpenMap.prodMap Homeomorph.unitBall.isOpenMap)
      periodic := fun s w => by simp [ν']
      injective := fun s s' w w' e => by
        have h1 := Prod.ext_iff.1 ((hd _).injective e)
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.1
        exact ⟨Homeomorph.unitBall.injective h1.2, m, sub_eq_iff_eq_add'.2 hm⟩ }
  have hcore : (⋃ i, range fun s : ℝ => ν' i (s, 0))ᶜ = φ '' E := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · rcases hcov.ge (mem_univ y) with h | h
      · exact h
      obtain ⟨x, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      have hw0 : w ≠ 0 := fun h0 => hy (mem_iUnion.2 ⟨eqv x, s, (hν0 _ s).trans (by
        rw [Equiv.symm_apply_apply, h0])⟩)
      have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
      refine ⟨a x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)),
        hoff x _ _ ?_ ?_, ?_⟩
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w)]
        exact hr.2.le
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
      · rw [hglue x w.arg (-s) ‖w‖ hr, neg_neg, Complex.norm_mul_exp_arg_mul_I]
    · intro y hy hy'
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy'
      exact hnc (eqv.symm i) s ((hν0 i s).symm ▸ (show ν' i (s, 0) ∈ φ '' E from hy) : _)
  -- the two descriptions of the complement of the cores
  let toA : C(E, ↥(⋃ i, range fun s : ℝ => ν' i (s, 0))ᶜ) :=
    ⟨fun p => ⟨φ p, hcore ▸ mem_image_of_mem φ p.2⟩, hemb.continuous.subtype_mk _⟩
  let e := hemb.isEmbedding.toHomeomorph
  let back : C(↥(⋃ i, range fun s : ℝ => ν' i (s, 0))ᶜ, E) :=
    ⟨fun y => e.symm ⟨y.1, (Set.range_domRestrict φ _).symm ▸ hcore ▸ y.2⟩,
      e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hback : ∀ p, back (toA p) = p := fun p => e.symm_apply_apply p
  have hrange : ∀ i, range (ν' i) ⊆ range (d (eqv.symm i)) := fun i =>
    range_subset_iff.2 fun q => mem_range_self _
  -- the parallels at the radius of the meridians
  have hm : ∀ i, ∃ (p : ↥(⋃ i, range fun s : ℝ => ν' i (s, 0))ᶜ) (μ : Path p p),
      (∀ s : I, (μ s : R) = ν' i (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
        (ρ.comap back).toFun μ = 1 := fun i => by
    have hc0 : (0 : ℝ) < (√2)⁻¹ := by positivity
    have hc1 : (√2)⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
    have hrad : ∀ r : I, 0 < 1 - r * (1 - (√2)⁻¹) ∧ 1 - r * (1 - (√2)⁻¹) ≤ (1 : ℝ) := fun r => by
      constructor <;> nlinarith [r.2.1, r.2.2]
    have hball : ∀ r : I, ((1 - r * (1 - (√2)⁻¹) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun r => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (hrad r).1.le]
      exact (hrad r).2
    have hF : ∀ (r : I) (s : ℝ), b (eqv.symm i) (Circle.exp s, ⟨_, hball r⟩) =
        a (eqv.symm i) (s, ((1 - r * (1 - (√2)⁻¹) : ℝ) : ℂ)) := fun r s => hb _ _ _
    have hFE : ∀ x : I × Circle, b (eqv.symm i) (x.2, ⟨_, hball x.1⟩) ∈ E := fun x => by
      rw [← Circle.exp_arg x.2, hF]
      exact hoff _ _ _ (mem_closedBall_zero_iff.1 (hball x.1))
        (Complex.ofReal_ne_zero.2 (hrad x.1).1.ne')
    let F : C(I × Circle, E) := ⟨fun x => ⟨_, hFE x⟩,
      ((b _).continuous.comp (continuous_snd.prodMk
        (Continuous.subtype_mk (by fun_prop) fun x => hball x.1))).subtype_mk hFE⟩
    let ℓ : I → C(Circle, E) := fun r => ⟨fun z => F (r, z), by fun_prop⟩
    have h1 : ρ.toFun (circleLoop (ℓ 1)) = 1 :=
      ρ.toFun_circleLoop_eq_one (f := ℓ 0) ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
        (hρ (eqv.symm i) _ fun z => by
          have h := hF 0 (z : ℂ).arg
          rw [Circle.exp_arg] at h
          exact h.trans (by simp))
    refine ⟨_, (circleLoop (ℓ 1)).map toA.continuous, fun s => ?_,
      (ρ.toFun_congr _ _ fun s => hback _).trans h1⟩
    have h2 := hglue (eqv.symm i) (2 * Real.pi * s) 0 (√2)⁻¹ ⟨hc0, hc1⟩
    have h3 : ((Homeomorph.unitBall (Complex.exp (2 * Real.pi * s * Complex.I)) : ball (0 : ℂ) 1) :
        ℂ) = (((√2)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
      have hn : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := by
        exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * s)
      rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, hn,
        Complex.real_smul]
      norm_num
    rw [neg_zero] at h2
    rw [hν', h3]
    exact (congrArg φ ((hF 1 (2 * Real.pi * s)).trans (by simp))).trans h2
  obtain ⟨t, ht⟩ := PathTransport.exists_comap_val_eq_of_tubes htube
    (fun i i' hi => (hdd fun h => hi (eqv.symm.injective h)).mono (hrange i) (hrange i'))
    (fun i => by simpa only [hν0] using hL (eqv.symm i)) (ρ.comap back) hm
  refine ⟨t, fun γ x y γ' hγ => ?_⟩
  have e1 := congrArg (fun θ => θ.toFun (γ.map toA.continuous)) ht
  refine (t.toFun_congr _ _ hγ).trans (e1.trans ?_)
  exact ρ.toFun_congr _ _ fun s => hback (γ s)

/-- **The parallels of the framed link of a graph clasper**, in the complement of its cores.  A path
transport in this complement which is trivial on them has a counterpart on the result of the
surgery, with the same values on the boundary. -/
theorem Cobordism.IsSurgeryAlong.exists_parallels {g f : ℕ} {M N : Cobordism g f}
    {P : M.InteriorPiece} {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Set P.space.carrier} {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : G.IsSurgeryTube U κ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier}
    (hκχ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (h : M.IsSurgeryAlong P κ N) :
    ∃ par : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 →
        C(Circle, ↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ),
      (∀ x z, (par x z : M.carrier) =
        P.map (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1))))) ∧
      ∀ ρ : PathTransport ↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ H,
        (∀ x, ρ.toFun (circleLoop (par x)) = 1) → ∃ t' : PathTransport N.carrier H,
          ∀ {p q : modelSurface g f} (γ : Path p q)
            {a b : ↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ} (γ' : Path a b),
            (∀ s, (γ' s : M.carrier) = M.param (γ s)) →
              t'.toFun (γ.map N.param.continuous) = ρ.toFun γ' := by
  obtain ⟨-, -, φ, ν, hreg, hmφ⟩ := h
  have hκ := hκ.isFramedTubes
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  let a : Fin G.numEdges × Bool → ℝ × ℂ → M.carrier := fun i => P.map ∘ κ i
  have hP := P.isOrientedPiece.1
  have ha : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      a (ends x) (t, w) = P.map (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :=
    fun x t w hw => congrArg P.map (hκχ x t w hw)
  have hac : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) := fun i =>
    hP.continuous.comp_continuousOn (hκ.2.1 i).continuousOn
  have hainj : ∀ i i', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a i q = a i' q' ↔ i = i' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun i i' q hq q' hq' => ⟨fun e => (hκ.2.2.2 i i' q hq q' hq').1 (hP.injective e),
      fun e => congrArg P.map ((hκ.2.2.2 i i' q hq q' hq').2 e)⟩
  choose b hb using fun x => exists_closedTubeMap (hac x) fun t t' v hv e =>
    (hainj x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, e⟩
  have hpt : ∀ i (z : Circle), b i (z, ⟨1, by simp⟩) = a i ((z : ℂ).arg, 1) := fun i z => by
    rw [← hb i (z : ℂ).arg ⟨1, by simp⟩, Circle.exp_arg]
  have hmem : ∀ i (z : Circle), b i (z, ⟨1, by simp⟩) ∈ (GraphClasper.tubeCores a)ᶜ := by
    intro i z hz
    rw [hpt] at hz
    obtain ⟨y, s, e⟩ := mem_iUnion.1 hz
    exact one_ne_zero ((hainj y i _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
      ⟨trivial, by simp⟩).1 e).2.1.symm
  let par : ∀ x, C(Circle, ↥(GraphClasper.tubeCores a)ᶜ) := fun x =>
    ⟨fun z => ⟨_, hmem (ends x) z⟩,
      ((b _).continuous.comp (by fun_prop)).subtype_mk (hmem (ends x))⟩
  refine ⟨par, fun x z => (hpt _ z).trans (ha x _ 1 (by simp)), fun ρ hρ1 => ?_⟩
  obtain ⟨t', ht'⟩ := hreg.exists_transport N.isTopologicalManifold hac hainj rfl ρ fun i ℓ hℓ => by
    obtain ⟨x, rfl⟩ := ends.surjective i
    rw [show ℓ = par x from ContinuousMap.ext fun z => Subtype.ext ((hℓ z).trans (hpt _ z).symm)]
    exact hρ1 x
  exact ⟨t', fun γ _ _ γ' hγ => ht' γ' _ fun s => (hmφ (γ s)).symm.trans (by rw [hγ])⟩

/-- A surgery along a clasper with `k` nodes keeps the representations in groups of nilpotency class
two if `k ≥ 2`, and those in groups of class three if `k ≥ 3`. -/
theorem Cobordism.IsYkSurgery.exists_transport_aux {g f k : ℕ} {M N : Cobordism g f}
    (h : M.IsYkSurgery k N) (hk : 2 ≤ k ∧ commutator H ≤ Subgroup.center H ∨
      3 ≤ k ∧ (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥) (t : PathTransport M.carrier H) :
    ∃ t' : PathTransport N.carrier H, t'.comap N.param = t.comap M.param := by
  obtain ⟨P, G, hconn, hA, rfl, U, κ, hκG, hS⟩ := h
  obtain ⟨ends, twist, χ, hat, -, hκχ⟩ := id hκG
  obtain ⟨par, hpar, hext⟩ := hS.exists_parallels (H := H) hκG hκχ
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  have hE : ∀ y ∈ (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ, ∀ (q : Fin G.numNodes × Fin 3)
      (s : ℝ), y ≠ P.map (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))) :=
    fun y hy q s e => hy (mem_iUnion.2
      ⟨ends (Sum.inr (Sum.inr q)), s, (congrArg P.map (hκχ _ s 0 (by simp))).trans e.symm⟩)
  have hcon := hat.connected_incidenceGraph hconn
  obtain ⟨ρ, hρ, hρ1⟩ := hk.elim
    (fun hk => hat.exists_transport hP hcon hA.1 hk.1 hk.2 t hE par hpar)
    fun hk => hat.exists_transport_three hP hcon hA.1 hk.1 hk.2 t hE par hpar
  obtain ⟨t', ht'⟩ := hext ρ hρ1
  refine ⟨t', PathTransport.ext' fun γ => ?_⟩
  let bd : C(modelSurface g f, ↥(GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ) :=
    ⟨fun p => ⟨M.param p, hS.2.1 p⟩, M.param.continuous.subtype_mk _⟩
  refine (ht' γ (γ.map bd.continuous) fun s => rfl).trans
    ((hρ _ fun s hs => ?_).trans (t.toFun_congr _ _ fun s => rfl))
  obtain ⟨w, hw⟩ := hs
  obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
  exact hint (hw ▸ M.range_param.le (mem_range_self (γ s)))

/-- **`Y_k`-surgery with `k ≥ 2` keeps the representations in groups of nilpotency class two**: a
representation of the fundamental groupoid of a cobordism in such a group has a counterpart on the
result of the surgery, with the same values on the boundary. -/
theorem Cobordism.IsYkSurgery.exists_transport {g f k : ℕ} {M N : Cobordism g f}
    (h : M.IsYkSurgery k N) (hk : 2 ≤ k) (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1)
    (t : PathTransport M.carrier H) :
    ∃ t' : PathTransport N.carrier H, t'.comap N.param = t.comap M.param :=
  h.exists_transport_aux (.inl ⟨hk, Subgroup.commutator_le.2 fun x _ y _ =>
    Subgroup.mem_center_iff.2 fun z =>
      (commutatorElement_eq_one_iff_mul_comm.1 (hH x y z)).symm⟩) t

/-- **`Y_k`-surgery with `k ≥ 3` keeps the representations in groups of nilpotency class three.** -/
theorem Cobordism.IsYkSurgery.exists_transport_three {g f k : ℕ} {M N : Cobordism g f}
    (h : M.IsYkSurgery k N) (hk : 3 ≤ k) (hH : (⊤ : Subgroup H).lowerCentralSeries 3 = ⊥)
    (t : PathTransport M.carrier H) :
    ∃ t' : PathTransport N.carrier H, t'.comap N.param = t.comap M.param :=
  h.exists_transport_aux (.inr ⟨hk, hH⟩) t

end FiniteTypeFoundations

end
