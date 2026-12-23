/-
Homomorphisms into a high twist have no extensions by themselves.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.TwistedHoms
import Canon.Lemmas.StatementNotions.GenusOne.LocalSequences
import Canon.Lemmas.StatementNotions.GenusOne.SelfExtensions

/-!
# Extensions of the homomorphisms into a high twist

Let `C` and `C'` be vector bundles on a projective scheme over a regular ring `R`, and let `B` be
the ring of the endomorphisms of `C'`.  If the fibres are small, the homomorphisms from `C` to a
high twist of `C'` have no extensions by themselves over `B`, and their endomorphisms over `B` are
those of `C`.

## Main results

* `FurtherNotions.TorusCentre.exists_subsingleton_ext`
-/

universe u

open CategoryTheory Abelian RingTheory.Sequence StatementNotions.GenusOne

namespace FurtherNotions.TorusCentre

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type} {x : ι → K}
  {V W : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

variable (R) in
/-- The fibres of the projective scheme with the homogeneous coordinates `x i` are small: at each
prime the points above it have a height that is smaller by at most `e`, where `e` is zero or less
than half of the height. -/
def HasSmallFibres (x : ι → K) : Prop :=
  ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ ξ.height) ∧
    ∀ i (P : Ideal (chartRing R x i)) [P.IsPrime],
      P.comap (algebraMap R (chartRing R x i)) = ξ → ξ.height ≤ P.height + e

variable {C : ∀ i, Submodule (chartRing R x i) V} {C' : ∀ i, Submodule (chartRing R x i) W}
  {B : Type u} [Ring B] [Algebra R B] [Module B W] [SMulCommClass K B W] [IsScalarTower R B W]

omit [Module R V] [IsScalarTower R K V] [Module R W] [IsScalarTower R K W] in
/-- Homomorphisms that generate those on a chart span all linear maps. -/
theorem span_twistedHoms_eq_top [IsDomain R] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {i : ι}
    (hO : integralClosure R K ≤ chartRing R x i) {P : Submodule (chartRing R x i) V} (hP : P.FG)
    {Q : Submodule (chartRing R x i) W} (hQ : Submodule.span K (Q : Set W) = ⊤)
    {Y : Set (V →ₗ[K] W)} {c : K} (hY : ∀ f : V →ₗ[K] W, (∀ v ∈ P, f v ∈ Q) →
      f ∈ Submodule.span (chartRing R x i) ((fun g => c • g) '' Y)) : Submodule.span K Y = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨s, hs, h⟩ := exists_forall_smul_apply_mem hO hP hQ f
  refine (Submodule.smul_mem_iff _
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hs)).1 ?_
  refine (Submodule.span_le (p := (Submodule.span K Y).restrictScalars (chartRing R x i))).2 ?_
    (hY (algebraMap R K s • f) h)
  rintro _ ⟨g, hg, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

/-- **No extensions**: a high twist. -/
theorem exists_subsingleton_ext [IsDomain R] [IsRegularRing R] [FaithfulSMul R K]
    [Algebra.IsAlgebraic R K] [Fintype ι] [Nonempty ι] [Module.Finite R B] [Module.Projective R B]
    [FiniteDimensional K V] [Nontrivial W] {d : ℕ} (hd : ringKrullDim R ≤ d)
    [∀ i, IsRegularRing (chartRing R x i)] (hO : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K)
    (hfib : HasSmallFibres R x) (hC : IsVectorBundle x C) (hC' : IsVectorBundle x C')
    (hB : ∀ i (b : B), ∀ w ∈ C' i, b • w ∈ C' i)
    (hB' : ∀ g : Module.End K W, (∀ i, ∀ w ∈ C' i, g w ∈ C' i) → ∃ b : B, ∀ w, g w = b • w)
    (τ : B →ₗ[R] R) (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    (hBd : ∀ M : ModuleCat.{u} B, Module.Finite B M → ∃ n : ℕ, HasProjectiveDimensionLE M n) :
    ∃ n₀, ∀ n ≥ n₀, ∃ Y : Submodule B (V →ₗ[K] W), (∀ f, f ∈ Y ↔ IsTwistedHom x C C' n f) ∧
      Module.Finite R Y ∧ Submodule.span K (Y : Set (V →ₗ[K] W)) = ⊤ ∧
      (∀ u : Y →ₗ[B] Y, ∃ g : Module.End K V, (∀ i, ∀ v ∈ C i, g v ∈ C i) ∧
        ∀ f, (u f : V →ₗ[K] W) = f ∘ₗ g) ∧
      (Module.Projective R (Y →ₗ[B] Y) →
        ∀ i, 0 < i → Subsingleton (Ext (ModuleCat.of B Y) (ModuleCat.of B Y) i)) := by
  have hO' (i) : integralClosure R K ≤ chartRing R x i := fun u hu => by
    obtain ⟨y, rfl⟩ := (hO i).isIntegral_iff.1 (IsIntegral.tower_top hu)
    exact y.2
  obtain ⟨n₀, h₀⟩ := exists_twistedHoms hO' hC hC' hB d
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨Y, hY, hfin, hgen, hreg⟩ := h₀ n hn
  refine ⟨Y, hY, hfin, span_twistedHoms_eq_top (hO' (Classical.arbitrary ι)) (hC.fg _)
    (hC'.span_eq_top _) fun f => (hgen _ f).1, exists_forall_eq_comp_of_charts _ hO C C'
    (fun i => ⟨hC.fg i, hC.projective i, hC.span_eq_top i⟩)
    (fun i => ⟨hC'.fg i, hC'.span_eq_top i⟩) hB' Y hgen, fun hproj i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  have : Module.Finite B Y := .of_restrictScalars_finite R B Y
  refine subsingleton_ext_self (fun ξ _ => inferInstance) τ hτ hBd (fun ξ _ => ?_) i
  obtain ⟨e, he, h⟩ := hfib ξ
  have hξ : ξ.height ≤ (d : ℕ) := by
    exact_mod_cast (Ideal.height_le_ringKrullDim_of_isPrime (I := ξ)).trans hd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ξ.height = k := ENat.ne_top_iff_exists.1 (fun h => by simp [h] at hξ)
    |>.imp fun _ h => h.symm
  rw [hk] at hξ he h
  obtain ⟨rs, hrs, hlen, hw⟩ := exists_forall_isWeaklyRegular_localized
    (O := fun i => chartRing R x i) (ξ := ξ) (n := k - e) fun i P _ hP => by
      rw [ENat.natCast_sub]
      exact tsub_le_iff_right.2 (h i P hP)
  refine ⟨e, hk ▸ he, rs, hrs, ?_, hreg ξ rs ?_ hw⟩
  · rw [hk, hlen]
    exact_mod_cast (by omega : k ≤ k - e + e)
  · have : k ≤ d := by exact_mod_cast hξ
    omega

end FurtherNotions.TorusCentre
