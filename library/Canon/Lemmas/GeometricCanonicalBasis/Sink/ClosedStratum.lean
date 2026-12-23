import Canon.Lemmas.GeometricCanonicalBasis.FlagCoarsening
import Canon.Lemmas.GeometricCanonicalBasis.FlagPoints
import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The strata of the space of representations at a sink

Let `i` be a sink of a quiver and let `t` be a dimension vector that vanishes at the other vertices.
A representation `x` of dimension `t + w` has a subrepresentation of dimension `w` if the rank of
the total map into the space at `i` is at most `w i`. If the rank is equal to `w i`, this
subrepresentation is unique, also for families of representations. So the scheme of these flags is a
closed subscheme of the open part where the rank is at least `w i`.

## Main results

* `eq_of_comp_flagMap_eq`: the subrepresentation is unique.
* `isClosedImmersion_of_isPullback`: the flags form a closed subscheme of the open part.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A proper subspace of a subspace `F` lies in a hyperplane of `F`. -/
theorem exists_hyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {G F : Submodule K V} (h : G < F) :
    ∃ H : Submodule K V, G ≤ H ∧ finrank K F = finrank K H + 1 := by
  obtain ⟨f, hf, hG⟩ := Submodule.exists_le_ker_of_lt_top (G.comap F.subtype)
    (lt_top_iff_ne_top.2 fun h' => h.not_ge (Submodule.comap_subtype_eq_top.1 h'))
  refine ⟨(LinearMap.ker f).map F.subtype, fun v hv => ⟨⟨v, h.le hv⟩, hG hv, rfl⟩, ?_⟩
  rw [Submodule.finrank_map_subtype_eq]
  exact (Module.Dual.finrank_ker_add_one_of_ne_zero hf).symm

/-- A subspace of the right dimension gives a flag with two steps. -/
theorem isFlagOfType_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {μ : Fin 2 → ℕ} {H : Submodule K V} (h₀ : finrank K V = μ 0 + μ 1)
    (h₁ : finrank K H = μ 1) : IsFlagOfType μ ![⊤, H, ⊥] where
  zero := rfl
  last := rfl
  le r := by fin_cases r; exacts [le_top, bot_le]
  finrank_castSucc r := by
    fin_cases r
    · exact (finrank_top K V).trans (h₀.trans (by rw [add_comm, ← h₁]; rfl))
    · exact h₁.trans ((zero_add _).symm.trans (congrArg (· + μ 1) (finrank_bot K V).symm))

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ} {i : I}
  {ν : Fin 2 → I → ℕ}

/-- A stable graded subspace gives a stable flag with two steps. -/
theorem mem_range_flagMap {d : I → ℕ} {K : Type u} [Field K]
    {x : Spec (.of K) ⟶ repSpace out inn k d} (F : ∀ j, Submodule K (Fin (d j) → K))
    (hd : ∀ j, d j = ν 0 j + ν 1 j) (hF : ∀ j, finrank K (F j) = ν 1 j)
    (hF' : ∀ h, ∀ v ∈ F (out h), (fieldMatrix x h).mulVec v ∈ F (inn h)) (s : Spec (.of K)) :
    x s ∈ Set.range (flagMap out inn k d ν) := by
  obtain ⟨V, hV⟩ := (exists_isStableFlag_iff (x := x) (ν := ν)).2 ⟨fun j => ![⊤, F j, ⊥],
    fun j => isFlagOfType_two (by rw [finrank_fin_fun, hd]) (hF j), fun r h v hv => by
      fin_cases r
      · exact Submodule.mem_top
      · exact hF' h v hv
      · obtain rfl : v = 0 := hv
        rw [Matrix.mulVec_zero]
        exact zero_mem _⟩
  obtain ⟨f, hf, -⟩ := exists_hom_flagScheme hV
  exact ⟨f s, by rw [← hf]; rfl⟩

/-- Let `i` be a vertex and let `x` be a representation over a field without a stable flag of the
type that has one more dimension at `i` in its quotient than `V`. If the image of `x` lies in a part
`G` of the step of `V`, then `G` is equal to this step at `i`. -/
theorem fieldSteps_le (ht : ∀ j ≠ i, t j = 0) (hν₀ : ν 0 i = t i + 1) (hν₁ : ν 1 i = w i - 1)
    (hν : ∀ j ≠ i, ν 0 j = 0 ∧ ν 1 j = w j) {K : Type u} [Field K]
    {x : Spec (.of K) ⟶ repSpace out inn k (t + w)}
    (hx : ∀ s, x s ∉ Set.range (flagMap out inn k (t + w) ν))
    {V : ∀ j, BundleFlag ((t + w) j) (fun r => ![t, w] r j) (Spec (.of K))}
    (G : ∀ j, Submodule K (Fin ((t + w) j) → K)) (hG : ∀ j, G j ≤ (V j).fieldSteps 1)
    (hG' : ∀ h v, (fieldMatrix x h).mulVec v ∈ G (inn h)) : (V i).fieldSteps 1 ≤ G i := by
  classical
  by_contra hlt
  obtain ⟨H, hGH, hH⟩ := exists_hyperplane (lt_of_le_not_ge (hG i) hlt)
  have h₁ : finrank K ((V i).fieldSteps 1) = w i := by
    have h := (V i).isFlagOfType_fieldSteps.finrank_castSucc 1
    have h' : finrank K ((V i).fieldSteps (Fin.last 2)) = 0 := by
      rw [(V i).isFlagOfType_fieldSteps.last, finrank_bot]
    exact h.trans ((congrArg (· + w i) h').trans (zero_add _))
  let F : ∀ j, Submodule K (Fin ((t + w) j) → K) := Function.update (fun _ => ⊤) i H
  have hF : F i = H := Function.update_self ..
  have hF' (j : I) (h : j ≠ i) : F j = ⊤ := Function.update_of_ne h ..
  refine hx default (mem_range_flagMap F (fun j => ?_) (fun j => ?_) (fun h v _ => ?_) _)
  · rcases eq_or_ne j i with rfl | h
    · simp [hν₀, hν₁]
      omega
    · simp [ht j h, hν j h]
  · rcases eq_or_ne j i with rfl | h
    · rw [hF, hν₁]
      omega
    · rw [hF' j h, finrank_top, (hν j h).2]
      simp [ht j h]
  · suffices h' : G (inn h) ≤ F (inn h) from h' (hG' h v)
    rcases eq_or_ne (inn h) i with h' | h'
    · rw [h', hF]
      exact hGH
    · rw [hF' _ h']
      exact le_top

/-- A submodule of the span of a part of a basis over a local ring is equal to this span if it has
the same image over a field. -/
theorem le_of_forall_comp_eq {O S : Type*} [CommRing O] [IsLocalRing O] [Field S] {n : ℕ}
    {J : Type*} [Finite J] (ψ : O →+* S) (b : Basis J O (Fin n → O)) (A : Set J)
    {N : Submodule O (Fin n → O)}
    (h : ∀ v ∈ Submodule.span O (b '' A), ∃ u ∈ N, ψ ∘ u = ψ ∘ v)
    (hN : N ≤ Submodule.span O (b '' A)) : Submodule.span O (b '' A) ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker ψ)
    (Submodule.fg_span (A.toFinite.image b)) ?_ fun v hv => ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ψ)
  · obtain ⟨u, hu, huv⟩ := h v hv
    refine Submodule.mem_sup.2 ⟨u, hu, v - u, ?_, add_sub_cancel u v⟩
    obtain ⟨b', hb'⟩ := exists_basis_comp ψ b
    have hz := sub_mem hv (hN hu)
    have h₀ (j : J) : ψ (b.repr (v - u) j) = 0 := by
      have := Fintype.ofFinite J
      have h₁ : ∑ j, ψ (b.repr (v - u) j) • b' j = 0 := funext fun a => by
        have h₂ := congrArg ψ (congrFun (b.sum_repr (v - u)) a)
        have h₃ : ψ (v a) - ψ (u a) = 0 := sub_eq_zero.2 (congrFun huv a).symm
        simpa [hb', h₃] using h₂
      exact Fintype.linearIndependent_iff.1 b'.linearIndependent _ h₁ j
    rw [← b.linearCombination_repr (v - u)]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem_smul (h₀ j) ?_
    exact Submodule.subset_span ⟨j, b.mem_span_image.1 hz hj, rfl⟩

/-- The step of a flag with a quotient of rank zero is everything. -/
theorem BundleFlag.sub_one_eq_top {n : ℕ} {μ : Fin 2 → ℕ} {T : Scheme.{u}} (V : BundleFlag n μ T)
    (h : μ 0 = 0) (s : T) : V.sub s 1 = ⊤ := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk s
  rw [hb, ← b.span_eq, flagStep]
  congr 1
  refine (congrArg _ (Set.eq_univ_of_forall fun j => ?_)).trans Set.image_univ
  obtain ⟨r, a⟩ := j
  fin_cases r
  · exact (h ▸ a).elim0
  · exact le_refl 1

/-- Let `f` and `g` be two flags with two steps that are stable under the same family of
representations, at a sink `i`. Where the rank of the representations is maximal, the step of `f`
at `i` lies in the step of `g`. -/
theorem flagPoint_sub_le (hi : ∀ h, out h ≠ i) (ht : ∀ j ≠ i, t j = 0) (hν₀ : ν 0 i = t i + 1)
    (hν₁ : ν 1 i = w i - 1) (hν : ∀ j ≠ i, ν 0 j = 0 ∧ ν 1 j = w j) {T : Scheme.{u}}
    {f g : T ⟶ flagScheme out inn k (t + w) ![t, w]}
    (hfg : f ≫ flagMap out inn k (t + w) ![t, w] = g ≫ flagMap out inn k (t + w) ![t, w])
    (hf : ∀ s, (f ≫ flagMap out inn k (t + w) ![t, w]) s ∉
      Set.range (flagMap out inn k (t + w) ν)) {K : Type u} [Field K] (z : Spec (.of K) ⟶ T)
    (p : Spec (.of K)) (hz : Function.Surjective (z.stalkMap p)) :
    (flagPoint f i).sub (z p) 1 ≤ (flagPoint g i).sub (z p) 1 := by
  let e := RingEquiv.ofBijective _ (fieldToStalk_bijective K p)
  let ψ := e.symm.toRingHom.comp (z.stalkMap p).hom
  have hψ : Function.Surjective ψ := e.symm.surjective.comp hz
  have : RingHomSurjective ψ := ⟨hψ⟩
  let L (n : ℕ) : (Fin n → T.presheaf.stalk (z p)) →ₛₗ[ψ] Fin n → K :=
    { toFun v := ψ ∘ v
      map_add' v v' := funext fun a => map_add ψ _ _
      map_smul' c v := funext fun a => map_mul ψ _ _ }
  have hL {n : ℕ} (v : Fin n → T.presheaf.stalk (z p)) :
      fieldToStalk K p ∘ L n v = z.stalkMap p ∘ v := funext fun a => e.apply_symm_apply _
  let G (j : I) := ((flagPoint f j).sub (z p) 1 ⊓ (flagPoint g j).sub (z p) 1).map (L _)
  have key : (flagPoint (z ≫ f) i).fieldSteps 1 ≤ G i := by
    refine fieldSteps_le (x := z ≫ f ≫ flagMap out inn k (t + w) ![t, w]) ht hν₀ hν₁ hν
      (fun s => hf (z s)) G (fun j => ?_) fun h v => ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [← BundleFlag.comp_mem_sub_iff _ p, hL, flagPoint_comp]
      exact Submodule.subset_span ⟨v, hv.1, rfl⟩
    · obtain ⟨v, rfl⟩ := hψ.comp_left v
      have h₁ : v ∈ (flagPoint f (out h)).sub (z p) 1 :=
        ((flagPoint f _).sub_one_eq_top (ht _ (hi h)) _).ge trivial
      have h₂ : v ∈ (flagPoint g (out h)).sub (z p) 1 :=
        ((flagPoint g _).sub_one_eq_top (ht _ (hi h)) _).ge trivial
      refine ⟨_, ⟨isStableFlag_flagPoint f (z p) 1 h v h₁,
        hfg ▸ isStableFlag_flagPoint g (z p) 1 h v h₂⟩, ?_⟩
      refine (fieldToStalk_bijective K p).1.comp_left ((hL _).trans ?_)
      refine (funext (RingHom.map_mulVec (z.stalkMap p).hom _ _)).trans ?_
      refine Eq.trans ?_ (mulVec_fieldToStalk _ h p _)
      rw [map_pointMatrix_stalkMap]
      exact congrArg _ (hL v).symm
  obtain ⟨b, hb⟩ := (flagPoint f i).exists_basis_stalk (z p)
  have hb₁ := hb 1
  rw [flagStep] at hb₁
  refine (hb₁.le.trans (le_of_forall_comp_eq ψ b _ (N := (flagPoint f i).sub (z p) 1 ⊓
    (flagPoint g i).sub (z p) 1) (fun v hv => ?_) (inf_le_left.trans hb₁.le))).trans inf_le_right
  obtain ⟨u, hu, huv⟩ := key (x := ψ ∘ v) (by
    rw [← BundleFlag.comp_mem_sub_iff _ p, flagPoint_comp]
    exact Submodule.subset_span ⟨v, hb₁.ge hv, (hL v).symm⟩)
  exact ⟨u, hu, huv⟩

/-- Let `i` be a sink and let `t` vanish at the other vertices. Where the rank at `i` is maximal, a
family of representations has at most one stable flag of type `(t, w)`. -/
theorem eq_of_comp_flagMap_eq (hi : ∀ h, out h ≠ i) (ht : ∀ j ≠ i, t j = 0) (hν₀ : ν 0 i = t i + 1)
    (hν₁ : ν 1 i = w i - 1) (hν : ∀ j ≠ i, ν 0 j = 0 ∧ ν 1 j = w j) {T : Scheme.{u}}
    {f g : T ⟶ flagScheme out inn k (t + w) ![t, w]}
    (hfg : f ≫ flagMap out inn k (t + w) ![t, w] = g ≫ flagMap out inn k (t + w) ![t, w])
    (hf : ∀ s, (f ≫ flagMap out inn k (t + w) ![t, w]) s ∉
      Set.range (flagMap out inn k (t + w) ν)) : f = g := by
  refine hom_flagScheme_ext hfg fun j => BundleFlag.ext_two_step fun s => ?_
  rcases eq_or_ne j i with rfl | h
  · let z : Spec (.of (T.residueField s)) ⟶ T := T.fromSpecResidueField s
    let p : Spec (.of (T.residueField s)) := (default : PrimeSpectrum (T.residueField s))
    have hp : z p = s := T.fromSpecResidueField_apply s p
    have hz : Function.Surjective (z.stalkMap p) :=
      (T.fromSpecResidueField s).stalkMap_surjective p
    rw [← hp]
    exact (flagPoint_sub_le hi ht hν₀ hν₁ hν hfg hf z p hz).antisymm
      (flagPoint_sub_le hi ht hν₀ hν₁ hν hfg.symm (hfg ▸ hf) z p hz)
  · rw [(flagPoint f j).sub_one_eq_top (ht j h), (flagPoint g j).sub_one_eq_top (ht j h)]

/-- Let `i` be a sink and let `t` vanish at the other vertices. Where the rank at `i` is maximal,
the representations with a stable flag of type `(t, w)` form a closed subscheme. -/
theorem isClosedImmersion_of_isPullback [Finite Ω] (hi : ∀ h, out h ≠ i) (ht : ∀ j ≠ i, t j = 0)
    (hν₀ : ν 0 i = t i + 1) (hν₁ : ν 1 i = w i - 1) (hν : ∀ j ≠ i, ν 0 j = 0 ∧ ν 1 j = w j)
    {P S : Scheme.{u}} {a : P ⟶ flagScheme out inn k (t + w) ![t, w]} {b : P ⟶ S}
    {x : S ⟶ repSpace out inn k (t + w)} (sq : IsPullback a b (flagMap out inn k (t + w) ![t, w]) x)
    (hx : ∀ s, x s ∉ Set.range (flagMap out inn k (t + w) ν)) : IsClosedImmersion b := by
  have h {T : Scheme.{u}} (f : T ⟶ P) :
      (f ≫ a) ≫ flagMap out inn k (t + w) ![t, w] = (f ≫ b) ≫ x := by
    rw [Category.assoc, sq.w, Category.assoc]
  refine (IsClosedImmersion.iff_isProper_and_mono b).2 ⟨MorphismProperty.of_isPullback sq
    (isProper_flagMap out inn k (t + w) ![t, w]), ⟨fun f g hfg => sq.hom_ext ?_ hfg⟩⟩
  exact eq_of_comp_flagMap_eq hi ht hν₀ hν₁ hν ((h f).trans (hfg ▸ (h g).symm)) fun s =>
    h f ▸ hx _

end ComparisonTheorems.GeometricCanonicalBasis
