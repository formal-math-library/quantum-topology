/-
Frames of the kernels of stabilised operators.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.CanonicalValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Frames of the kernels of stabilised operators

The kernels of the stabilised operators are a vector bundle over the space of the operators which a
subspace `V` stabilises: a basis of one kernel extends to a continuous family of bases for all
nearby operators.  Along a path of self-adjoint Fredholm operators one `V` stabilises all operators,
and the kernels have a continuous family of bases over the whole interval.

## Main results

* `FurtherNotions.OrientationTransport.exists_isFrame`: local frames.
* `FurtherNotions.OrientationTransport.exists_stabiliser`: a common stabiliser.
* `FurtherNotions.OrientationTransport.exists_continuousOn_isFrame`: frames along a path.
-/

open Module Set Filter Topology

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {T : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗} {n : ℕ}

/-- The vectors `w` are a basis of the kernel of the stabilised operator. -/
def IsFrame (T : X →L[ℝ] 𝓗) (V : Submodule ℝ 𝓗) (w : Fin n → X × V) : Prop :=
  ∃ b : Basis (Fin n) ℝ (stabilisedKer T V), ∀ i, (b i : X × V) = w i

omit [CompleteSpace 𝓗] [CompleteSpace X] in
/-- The stabilised operators depend continuously on the operator. -/
theorem continuous_stabilised : Continuous fun T : X →L[ℝ] 𝓗 => stabilised T V := by
  have h : (fun T : X →L[ℝ] 𝓗 => stabilised T V) = fun T =>
      T ∘L ContinuousLinearMap.fst ℝ X V + V.subtypeL ∘L ContinuousLinearMap.snd ℝ X V := by
    funext T
    ext a <;> simp [stabilised]
  rw [h]
  exact (continuous_id.clm_comp continuous_const).add continuous_const

/-- A basis of the kernel of a stabilised operator extends to a continuous family of bases of the
kernels for all operators nearby, which are dual to fixed functionals. -/
theorem exists_isFrame [FiniteDimensional ℝ V] (hV : Function.Surjective (stabilised T V))
    (e : Basis (Fin n) ℝ (stabilisedKer T V)) :
    ∃ (E : (X →L[ℝ] 𝓗) → Fin n → X × V) (l : X × V →L[ℝ] (Fin n → ℝ)), (∀ i, E T i = e i) ∧
      ∀ᶠ S in 𝓝 T, ContinuousAt E S ∧ Function.Surjective (stabilised S V) ∧ IsFrame S V (E S) ∧
        ∀ i, l (E S i) = Pi.single i 1 := by
  have hfin : FiniteDimensional ℝ (stabilisedKer T V) := Module.Finite.of_basis e
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (stabilisedKer T V)
  set l : X × V →L[ℝ] (Fin n → ℝ) := (e.equivFunL : _ →L[ℝ] (Fin n → ℝ)) ∘L P with hl
  have hlK : ∀ a : stabilisedKer T V, l a = e.equivFun a := fun a => by
    change e.equivFun (P a) = _
    rw [hP]
  set B : (X →L[ℝ] 𝓗) → X × V →L[ℝ] 𝓗 × (Fin n → ℝ) := fun S => (stabilised S V).prod l with hB
  have hBc : Continuous B := by
    have h : B = fun S => ContinuousLinearMap.inl ℝ 𝓗 (Fin n → ℝ) ∘L stabilised S V +
        ContinuousLinearMap.inr ℝ 𝓗 (Fin n → ℝ) ∘L l := by
      funext S
      ext a <;> simp [hB]
    rw [h]
    exact (continuous_const.clm_comp continuous_stabilised).add continuous_const
  have hBT : Function.Bijective (B T) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun ⟨y, c⟩ => ?_⟩
    · have h1 : a ∈ stabilisedKer T V := congrArg Prod.fst ha
      have h2 : l a = 0 := congrArg Prod.snd ha
      rw [show l a = e.equivFun ⟨a, h1⟩ from hlK ⟨a, h1⟩, LinearEquiv.map_eq_zero_iff] at h2
      exact congrArg Subtype.val h2
    · obtain ⟨a, rfl⟩ := hV y
      refine ⟨a + e.equivFun.symm (c - l a), Prod.ext ?_ ?_⟩
      · change stabilised T V (a + _) = _
        rw [map_add, show stabilised T V (e.equivFun.symm (c - l a) : stabilisedKer T V) = 0 from
          (e.equivFun.symm (c - l a)).2, add_zero]
      · change l (a + _) = _
        rw [map_add, hlK, LinearEquiv.apply_symm_apply, add_sub_cancel]
  set g : (X × V) ≃L[ℝ] 𝓗 × (Fin n → ℝ) := ContinuousLinearEquiv.ofBijective (B T)
    (LinearMap.ker_eq_bot.2 hBT.1) (LinearMap.range_eq_top.2 hBT.2)
  have hg : (g : X × V →L[ℝ] 𝓗 × (Fin n → ℝ)) = B T := by ext <;> rfl
  refine ⟨fun S i => (B S).inverse (0, Pi.single i 1), l, fun i => ?_, ?_⟩
  · beta_reduce
    rw [← hg, ContinuousLinearMap.inverse_equiv]
    refine g.symm_apply_eq.2 (Prod.ext (e i).2.symm ?_)
    funext k
    change Pi.single (M := fun _ => ℝ) i 1 k = l (e i) k
    rw [hlK, Basis.equivFun_self, Pi.single_apply]
    simp only [eq_comm]
  · have h1 := (hBc.tendsto T).eventually (hg ▸ g.nhds)
    filter_upwards [h1] with S ⟨g', hg'⟩
    have hE : ∀ c, (B S).inverse (0, c) = g'.symm (0, c) := fun c => by
      rw [← hg', ContinuousLinearMap.inverse_equiv]
      rfl
    have hS : ∀ a, g' a = (stabilised S V a, l a) := fun a =>
      congrArg (fun f : X × V →L[ℝ] 𝓗 × (Fin n → ℝ) => f a) hg'
    have hS0 : ∀ c, stabilised S V (g'.symm (0, c)) = 0 ∧ l (g'.symm (0, c)) = c := fun c => by
      have h2 := hS (g'.symm (0, c))
      rw [g'.apply_symm_apply] at h2
      exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
    refine ⟨?_, fun y => ?_, ?_, fun i => by rw [hE]; exact (hS0 _).2⟩
    · have h2 : ContinuousAt (fun S => (B S).inverse) S := by
        have h3 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) g').continuousAt
        rw [hg'] at h3
        exact ContinuousAt.comp (f := B) h3 hBc.continuousAt
      exact continuousAt_pi.2 fun i => h2.clm_apply continuousAt_const
    · refine ⟨g'.symm (y, 0), ?_⟩
      have h2 := hS (g'.symm (y, 0))
      rw [g'.apply_symm_apply] at h2
      exact (congrArg Prod.fst h2).symm
    · let f : stabilisedKer S V ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective
        ((l : X × V →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ (stabilisedKer S V).subtype)
        ⟨(injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (by
          have h2 : g' a = 0 := (hS a).trans
            (Prod.ext_iff.2 ⟨LinearMap.mem_ker.1 a.2, (ha : l a = 0)⟩)
          exact g'.injective (h2.trans (map_zero g').symm)),
          fun c => ⟨⟨g'.symm (0, c), (hS0 c).1⟩, (hS0 c).2⟩⟩
      refine ⟨Basis.ofEquivFun f, fun i => ?_⟩
      have h2 : Basis.ofEquivFun f i = ⟨g'.symm (0, Pi.single i 1), (hS0 _).1⟩ := by
        refine f.injective ?_
        rw [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
        exact (hS0 _).2.symm
      exact (congrArg Subtype.val h2).trans (hE _).symm

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Linear combinations of the vectors of a frame, with the coefficients that take one basis of a
space to another. -/
theorem IsFrame.combine {A : Type*} [AddCommGroup A] [Module ℝ A] {w : Fin n → X × V}
    (h : IsFrame T V w) (b b' : Basis (Fin n) ℝ A) :
    IsFrame T V fun l => ∑ i, b'.repr (b l) i • w i := by
  obtain ⟨c, hc⟩ := h
  refine ⟨b.map (b'.equiv c (Equiv.refl _)), fun l => ?_⟩
  have h1 : b'.equiv c (Equiv.refl _) (b l) = ∑ i, b'.repr (b l) i • c i := by
    conv_lhs => rw [← b'.sum_repr (b l), map_sum]
    simp only [map_smul, Basis.equiv_apply, Equiv.refl_apply]
  have h2 := congrArg (stabilisedKer T V).subtype h1
  rw [map_sum] at h2
  rw [Basis.map_apply]
  exact h2.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Submodule.subtype_apply, hc])

/-- The kernels of the stabilised operators along a path of self-adjoint Fredholm operators have a
continuous family of bases. -/
theorem exists_continuousOn_isFrame [FiniteDimensional ℝ V] {j : X →L[ℝ] 𝓗} {F : ℝ → X →L[ℝ] 𝓗}
    {α β : ℝ} (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t))
    (hV : ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V)) (hn : finrank ℝ V = n) :
    ∃ E : ℝ → Fin n → X × V, ContinuousOn E (Icc α β) ∧ ∀ t ∈ Icc α β, IsFrame (F t) V (E t) := by
  have hbase : ∀ t ∈ Icc α β, Nonempty (Basis (Fin n) ℝ (stabilisedKer (F t) V)) := fun t ht => by
    obtain ⟨p, q, -, -, b, v, -⟩ := exists_isAdapted (hreg t ht) (hV t ht)
    rw [finrank_eq_of_basis v, Nat.add_comm] at hn
    exact ⟨b.reindex (finCongr hn)⟩
  have key : ∀ t : Icc α β, ∃ (U : Set ℝ) (E : ℝ → Fin n → X × V), IsOpen U ∧ (t : ℝ) ∈ U ∧
      ∀ s ∈ U ∩ Icc α β, ContinuousWithinAt E (Icc α β) s ∧ IsFrame (F s) V (E s) := by
    rintro ⟨t, ht⟩
    obtain ⟨b⟩ := hbase t ht
    obtain ⟨E, _, -, hE⟩ := exists_isFrame (hV t ht) b
    obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.1 ((hF t ht).eventually hE)
    exact ⟨U, fun s => E (F s), hU, htU, fun s hs =>
      ⟨(hsub hs).1.comp_continuousWithinAt (hF s hs.2), (hsub hs).2.2.1⟩⟩
  choose U E hU hmem hE using key
  obtain ⟨u, hu0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  have hind : ∀ k, ∃ G : ℝ → Fin n → X × V, ContinuousOn G (Icc α (u k)) ∧
      ∀ s ∈ Icc α (u k : ℝ), IsFrame (F s) V (G s) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b⟩ := hbase α (left_mem_Icc.2 hαβ)
      refine ⟨fun _ i => b i, continuousOn_const, fun s hs => ?_⟩
      rw [hu0, Icc_self, mem_singleton_iff] at hs
      subst hs
      exact ⟨b, fun i => rfl⟩
    | succ k ih =>
      obtain ⟨G, hGc, hG⟩ := ih
      obtain ⟨i, hi⟩ := hsub k
      have hle : (u k : ℝ) ≤ u (k + 1) := hmono k.le_succ
      have hpiece : ∀ s ∈ Icc (u k : ℝ) (u (k + 1)), s ∈ U i ∩ Icc α β := fun s hs => by
        have hsI : s ∈ Icc α β := Icc_subset_Icc (u k).2.1 (u (k + 1)).2.2 hs
        exact ⟨hi (show (⟨s, hsI⟩ : Icc α β) ∈ Icc (u k) (u (k + 1)) from hs), hsI⟩
      obtain ⟨b, hb⟩ := hG (u k) (right_mem_Icc.2 (u k).2.1)
      obtain ⟨b', hb'⟩ := (hE i _ (hpiece _ (left_mem_Icc.2 hle))).2
      set G' : ℝ → Fin n → X × V := fun s l => ∑ r, b'.repr (b l) r • E i s r with hG'
      have hG'c : ContinuousOn G' (Icc (u k : ℝ) (u (k + 1))) := fun s hs => by
        have h1 := (hE i s (hpiece s hs)).1.mono fun r hr => (hpiece r hr).2
        refine tendsto_pi_nhds.2 fun l => tendsto_finsetSum _ fun r _ => ?_
        exact ((tendsto_pi_nhds.1 h1) r).const_smul _
      have hG'k : G' (u k) = G (u k) := funext fun l => by
        have h1 := congrArg (stabilisedKer (F (u k)) V).subtype (b'.sum_repr (b l))
        rw [map_sum] at h1
        rw [← hb, ← Submodule.subtype_apply, ← h1]
        exact Finset.sum_congr rfl fun r _ => by rw [map_smul, Submodule.subtype_apply, hb']
      set H : ℝ → Fin n → X × V := fun s => if s ≤ u k then G s else G' s
      have hleft : ∀ s ∈ Icc α (u k : ℝ), H s = G s := fun s hs => if_pos hs.2
      have hright : ∀ s ∈ Icc (u k : ℝ) (u (k + 1)), H s = G' s := fun s hs => by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h, hG'k]
          exact if_pos le_rfl
        · exact if_neg (not_le.2 h)
      have hunion : Icc α (u (k + 1) : ℝ) = Icc α (u k : ℝ) ∪ Icc (u k : ℝ) (u (k + 1)) :=
        (Icc_union_Icc_eq_Icc (u k).2.1 hle).symm
      refine ⟨H, ?_, fun s hs => ?_⟩
      · rw [hunion]
        exact (hGc.congr hleft).union_of_isClosed (hG'c.congr hright) isClosed_Icc isClosed_Icc
      · rw [hunion] at hs
        rcases hs with hs | hs
        · rw [hleft s hs]
          exact hG s hs
        · rw [hright s hs]
          exact (hE i s (hpiece s hs)).2.combine b b'
  obtain ⟨G, hGc, hG⟩ := hind m
  rw [hm m le_rfl] at hGc hG
  exact ⟨G, hGc, hG⟩

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A space which contains a stabiliser is a stabiliser. -/
theorem surjective_stabilised_mono {W : Submodule ℝ 𝓗} (h : V ≤ W)
    (hV : Function.Surjective (stabilised T V)) : Function.Surjective (stabilised T W) := by
  intro y
  obtain ⟨⟨x, w⟩, hxw⟩ := hV y
  exact ⟨(x, ⟨w, h w.2⟩), hxw⟩

/-- One space of finite dimension stabilises all operators of a path of self-adjoint Fredholm
operators. -/
theorem exists_stabiliser {j : X →L[ℝ] 𝓗} {F : ℝ → X →L[ℝ] 𝓗} {α β : ℝ}
    (hF : ContinuousOn F (Icc α β)) (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t)) :
    ∃ V : Submodule ℝ 𝓗, FiniteDimensional ℝ V ∧
      ∀ t ∈ Icc α β, Function.Surjective (stabilised (F t) V) := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ V : Submodule ℝ 𝓗, FiniteDimensional ℝ V ∧
    ∀ t ∈ s, Function.Surjective (stabilised (F t) V)) ⟨⊥, inferInstance, fun t ht => ht.elim⟩
    (fun s t hst ⟨V, hV, h⟩ => ⟨V, hV, fun r hr => h r (hst hr)⟩) ?_ fun t ht => ?_
  · rintro s t ⟨V, hV, h⟩ ⟨W, hW, h'⟩
    refine ⟨V ⊔ W, inferInstance, fun r hr => ?_⟩
    rcases hr with hr | hr
    · exact surjective_stabilised_mono le_sup_left (h r hr)
    · exact surjective_stabilised_mono le_sup_right (h' r hr)
  · have := (hreg t ht).finiteDimensional_ker
    set W := (LinearMap.ker (F t : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗)
    have hW : Function.Surjective (stabilised (F t) W) := fun y => by
      obtain ⟨a, ha⟩ := (hreg t ht).exists_apply_eq (y := y - W.starProjection y) fun z hz =>
        Submodule.inner_right_of_mem_orthogonal (K := W) ⟨z, hz, rfl⟩
          (W.sub_starProjection_mem_orthogonal y)
      refine ⟨(a, ⟨_, W.starProjection_apply_mem y⟩), ?_⟩
      simp [stabilised, ha]
    obtain ⟨p, q, -, -, b, -, -⟩ := exists_isAdapted (hreg t ht) hW
    obtain ⟨E, _, -, hE⟩ := exists_isFrame hW b
    exact ⟨{s | Function.Surjective (stabilised (F s) W)},
      (hF t ht).eventually (hE.mono fun S hS => hS.2.1), W, inferInstance, fun s hs => hs⟩

end FurtherNotions.OrientationTransport
