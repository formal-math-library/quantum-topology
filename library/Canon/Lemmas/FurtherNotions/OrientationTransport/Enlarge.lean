/-
Canonical values of frames for a larger stabiliser.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.FrameValue

/-!
# Larger stabilisers

A frame of the kernel of the operator stabilised by `V` extends to a frame for a larger stabiliser
`W`.  The canonical values of the two differ by a sign, which depends only on the dimensions, and by
the determinant of the new vectors modulo `V`.

## Main results

* `FurtherNotions.OrientationTransport.exists_extend_frame`: extended frames.
* `FurtherNotions.OrientationTransport.HasFrameValue.eq_of_append`: the canonical values.
-/

open Module Set Filter Topology

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {V W : Submodule ℝ 𝓗}
  {n k : ℕ}

/-- The inclusion of the pairs for `V` in those for a larger space `W`. -/
def inclPair (hVW : V ≤ W) : X × V →ₗ[ℝ] X × W :=
  LinearMap.id.prodMap (Submodule.inclusion hVW)

/-- The inclusion of pairs takes the kernel of the stabilised operator to that for the larger
space. -/
theorem inclPair_mem {hVW : V ≤ W} {a : X × V} (ha : a ∈ stabilisedKer T V) :
    inclPair hVW a ∈ stabilisedKer T W :=
  mem_stabilisedKer.2 (mem_stabilisedKer.1 ha)

/-- A basis of `V` extends to a basis of a larger space. -/
theorem exists_extend_basis (hVW : V ≤ W) [FiniteDimensional ℝ W] (v : Basis (Fin n) ℝ V) :
    ∃ (k : ℕ) (w : Basis (Fin (n + k)) ℝ W) (y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)),
      (∀ i, w (Fin.castAdd k i) = Submodule.inclusion hVW (v i)) ∧
        ∀ l, (V.submoduleOf W).mkQ (w (Fin.natAdd n l)) = y l := by
  obtain ⟨w, hw1, hw2⟩ := exists_basis_append (V.submoduleOf W).mkQ_surjective
    (v.map ((Submodule.submoduleOfEquivOfLe hVW).symm.trans
      (LinearEquiv.ofEq _ _ (V.submoduleOf W).ker_mkQ.symm))) (finBasis ℝ (W ⧸ V.submoduleOf W))
  exact ⟨_, w, _, fun i => hw1 i, hw2⟩

/-- A basis of the kernel of the operator stabilised by `V` extends to a basis of the kernel for a
larger stabiliser, with given new vectors modulo `V`. -/
theorem exists_extend_frame (hVW : V ≤ W) (hV : Function.Surjective (stabilised T V))
    (e : Basis (Fin n) ℝ (stabilisedKer T V)) (y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)) :
    ∃ e' : Basis (Fin (n + k)) ℝ (stabilisedKer T W),
      (∀ i, (e' (Fin.castAdd k i) : X × W) = inclPair hVW (e i)) ∧
        ∀ l, (V.submoduleOf W).mkQ (e' (Fin.natAdd n l) : X × W).2 = y l := by
  set f : stabilisedKer T W →ₗ[ℝ] W ⧸ V.submoduleOf W :=
    (V.submoduleOf W).mkQ ∘ₗ LinearMap.snd ℝ X W ∘ₗ (stabilisedKer T W).subtype
  have hf : Function.Surjective f := fun z => by
    obtain ⟨z, rfl⟩ := (V.submoduleOf W).mkQ_surjective z
    obtain ⟨⟨x, a⟩, ha⟩ := hV (-z)
    have h1 : T x + a = -z := by simpa [stabilised] using ha
    refine ⟨⟨(x, Submodule.inclusion hVW a + z), mem_stabilisedKer.2 ?_⟩, ?_⟩
    · change T x + ((a : 𝓗) + z) = 0
      rw [← add_assoc, h1, neg_add_cancel]
    · change (V.submoduleOf W).mkQ (Submodule.inclusion hVW a + z) = _
      rw [map_add, show (V.submoduleOf W).mkQ (Submodule.inclusion hVW a) = 0 from
        (Submodule.Quotient.mk_eq_zero _).2 a.2, zero_add]
  obtain ⟨N, hN⟩ : ∃ N : stabilisedKer T V ≃ₗ[ℝ] LinearMap.ker f,
      ∀ a, ((N a : stabilisedKer T W) : X × W) = inclPair hVW a :=
    ⟨LinearEquiv.ofBijective ((((inclPair hVW).domRestrict _).codRestrict (stabilisedKer T W)
      fun a => inclPair_mem a.2).codRestrict (LinearMap.ker f) fun a =>
        (Submodule.Quotient.mk_eq_zero _).2 (a : X × V).2.2) ⟨fun a b hab => by
          have h1 := congrArg (fun c : LinearMap.ker f => ((c : stabilisedKer T W) : X × W)) hab
          have h2 := congrArg (fun c : X × W => c.1) h1
          have h3 := congrArg (fun c : X × W => (c.2 : 𝓗)) h1
          exact Subtype.ext (Prod.ext h2 (Subtype.ext h3)), fun a => by
          have h1 : (((a : stabilisedKer T W) : X × W).2 : 𝓗) ∈ V :=
            (Submodule.Quotient.mk_eq_zero (V.submoduleOf W)).1 a.2
          exact ⟨⟨(((a : stabilisedKer T W) : X × W).1, ⟨_, h1⟩),
            mem_stabilisedKer.2 (mem_stabilisedKer.1 (a : stabilisedKer T W).2)⟩,
            Subtype.ext (Subtype.ext rfl)⟩⟩, fun a => rfl⟩
  obtain ⟨e', he1, he2⟩ := exists_basis_append hf (e.map N) y
  exact ⟨e', fun i => by rw [he1, Basis.map_apply, hN], he2⟩

/-- The determinant of an extended frame. -/
theorem frameDet_append (hVW : V ≤ W) {v : Basis (Fin n) ℝ V} {w : Basis (Fin (n + k)) ℝ W}
    {y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)}
    (hwv : ∀ i, w (Fin.castAdd k i) = Submodule.inclusion hVW (v i))
    (hwy : ∀ l, (V.submoduleOf W).mkQ (w (Fin.natAdd n l)) = y l) (b : Fin n → X × V)
    (c : Fin k → X × W) :
    frameDet w (Fin.append (fun i => inclPair hVW (b i)) c) =
      frameDet v b * y.det fun l => (V.submoduleOf W).mkQ (c l).2 := by
  have h0 : ∀ z : V, (V.submoduleOf W).mkQ (Submodule.inclusion hVW z) = 0 := fun z =>
    (Submodule.Quotient.mk_eq_zero _).2 z.2
  have h1 : ∀ (z : W) l, w.repr z (Fin.natAdd n l) = y.repr ((V.submoduleOf W).mkQ z) l := by
    intro z l
    have key : w.coord (Fin.natAdd n l) = y.coord l ∘ₗ (V.submoduleOf W).mkQ := w.ext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [LinearMap.comp_apply, hwv, h0, map_zero, ← hwv, Basis.coord_apply, Basis.repr_self]
        exact Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)
      · simp only [LinearMap.comp_apply, hwy, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_apply, Fin.natAdd_inj]
    exact congrArg (fun g : W →ₗ[ℝ] ℝ => g z) key
  have h2 : ∀ (z : V) i, w.repr (Submodule.inclusion hVW z) (Fin.castAdd k i) = v.repr z i := by
    intro z i
    have key : w.coord (Fin.castAdd k i) ∘ₗ Submodule.inclusion hVW = v.coord i := v.ext fun l => by
      simp only [LinearMap.comp_apply, ← hwv, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, Fin.castAdd_inj]
    exact congrArg (fun g : V →ₗ[ℝ] ℝ => g z) key
  rw [frameDet, frameDet, Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have h3 : (w.toMatrix fun i => (Fin.append (fun i => inclPair hVW (b i)) c i).2).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks (v.toMatrix fun i => (b i).2)
        (Matrix.of fun i l => w.repr (c l).2 (Fin.castAdd k i)) 0
        (y.toMatrix fun l => (V.submoduleOf W).mkQ (c l).2) := by
    ext r s
    rcases r with i | l <;> rcases s with i' | l' <;>
      simp [Basis.toMatrix_apply, h1, ← h2, inclPair, h0]
  rw [h3, Matrix.det_fromBlocks_zero₂₁]

omit [NormedSpace ℝ X] in
/-- The determinant of vectors modulo `V` depends continuously on them. -/
theorem continuous_det_mkQ [FiniteDimensional ℝ W] (y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)) :
    Continuous fun c : Fin k → X × W => y.det fun l => (V.submoduleOf W).mkQ (c l).2 :=
  Continuous.matrix_det (continuous_matrix fun i l =>
    (LinearMap.continuous_of_finiteDimensional (y.coord i ∘ₗ (V.submoduleOf W).mkQ)).comp
      (continuous_snd.comp (continuous_apply l)))

/-- **The canonical value for a larger stabiliser**: up to a sign which depends only on the numbers
of vectors it is multiplied by the determinant of the new vectors modulo `V`. -/
theorem HasFrameValue.eq_of_append [CompleteSpace X] [CompleteSpace 𝓗] (hVW : V ≤ W)
    (hV : Function.Surjective (stabilised T V)) {v : Basis (Fin n) ℝ V}
    {w : Basis (Fin (n + k)) ℝ W} {y : Basis (Fin k) ℝ (W ⧸ V.submoduleOf W)}
    (hwv : ∀ i, w (Fin.castAdd k i) = Submodule.inclusion hVW (v i))
    (hwy : ∀ l, (V.submoduleOf W).mkQ (w (Fin.natAdd n l)) = y l) {b : Fin n → X × V}
    {c : Fin k → X × W} {r r' : ℝ} (h : HasFrameValue j T v b r)
    (h' : HasFrameValue j T w (Fin.append (fun i => inclPair hVW (b i)) c) r') :
    (-1) ^ ((n + k) * (n + k + 1) / 2) * r' =
      (-1) ^ (n * (n + 1) / 2) * r * y.det fun l => (V.submoduleOf W).mkQ (c l).2 := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hfin' : FiniteDimensional ℝ W := Module.Finite.of_basis w
  have hW := surjective_stabilised_mono hVW hV
  obtain ⟨e, -, he, -, -⟩ := id h
  obtain ⟨e', s', he', hs', hr'⟩ := id h'
  obtain ⟨E, _, hET, hE⟩ := exists_isFrame hV e
  obtain ⟨E', _, hET', hE'⟩ := exists_isFrame hW e'
  have hbE : b = E T := funext fun i => by rw [hET, he]
  have hcE : ∀ l, c l = E' T (Fin.natAdd n l) := fun l => by
    rw [hET', he', Fin.append_right]
  have h1 : Tendsto (fun δ : ℝ => T + δ • j) (𝓝[≠] 0) (𝓝 T) := by
    have h2 : Continuous fun δ : ℝ => T + δ • j := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have hincl : Continuous (inclPair hVW : X × V → X × W) :=
    continuous_fst.prodMk ((LinearMap.continuous_of_finiteDimensional
      (Submodule.inclusion hVW)).comp continuous_snd)
  have hlimE := hE.self_of_nhds.1.tendsto.comp h1
  have hlimE' := hE'.self_of_nhds.1.tendsto.comp h1
  have key := tendsto_det hs' hr' (w := fun δ => Fin.append
      (fun i => inclPair hVW (E (T + δ • j) i)) fun l => E' (T + δ • j) (Fin.natAdd n l)) (by
    filter_upwards [h1.eventually hE, h1.eventually hE']
      with δ ⟨_, _, ⟨f, hf⟩, _⟩ ⟨_, _, ⟨f', hf'⟩, _⟩
    refine Fin.addCases (fun i => ?_) fun l => ?_
    · rw [Fin.append_left, ← hf]
      exact inclPair_mem (f i).2
    · rw [Fin.append_right, ← hf']
      exact (f' _).2) (Fin.addCases (fun i => by
        simp only [Fin.append_left, he']
        rw [hbE]
        exact (hincl.tendsto _).comp ((tendsto_pi_nhds.1 hlimE) i)) fun l => by
        simp only [Fin.append_right, he', hcE]
        exact (tendsto_pi_nhds.1 hlimE') _)
  refine tendsto_nhds_unique key ?_
  rw [hbE] at h
  have h2 := (h.tendsto hE.self_of_nhds.1 (hE.mono fun S hS => hS.2.2.1)).mul
    (((continuous_det_mkQ (X := X) y).tendsto c).comp (f := fun δ l =>
      E' (T + δ • j) (Fin.natAdd n l)) (tendsto_pi_nhds.2 fun l => by
        rw [hcE]
        exact (tendsto_pi_nhds.1 hlimE') _))
  refine h2.congr fun δ => ?_
  have h3 := frameDet_append hVW hwv hwy (E (T + δ • j)) fun l => E' (T + δ • j) (Fin.natAdd n l)
  rw [frameDet] at h3
  rw [h3, mul_div_right_comm]
  rfl

end FurtherNotions.OrientationTransport
