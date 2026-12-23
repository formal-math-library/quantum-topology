import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdeal
import Canon.Lemmas.LanglandsStatement.Hecke.LatticeCoordinates

/-!
# Coordinates of bounded modifications of a torsor

On a band ideal `I ⊂ S` a modification of a torsor is bounded by `m` when `Iᵐ` moves its lattice
and the given one into each other.  Its coordinates are those of `Iᵐ` times its lattice, which
contains `I²ᵐ` times the given one.  Bounded modifications with given coordinates of a lattice
form a closed part of the parameters.

## Main definitions

* `BeilinsonDrinfeldGrassmannian.IsModificationCoords`: coordinates of a bounded modification.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsModificationCoords.projective_quotient`
* `BeilinsonDrinfeldGrassmannian.exists_ideal_isModificationCoords`
-/

noncomputable section

universe u

open HopfAlgebra RightComodule
open scoped TensorProduct
open Grassmannian (extendSubmodule)

namespace BeilinsonDrinfeldGrassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {R S K : Type u} [CommRing R] [CommRing S] [CommRing K] [Algebra R S] [Algebra k S]
  [Algebra k K] [Algebra S K] [IsScalarTower k S K]
  {P₀ : AffineTorsor k H S} {P : AffineTorsor k H K} [Algebra S P] [IsScalarTower S K P]
  {n : ℕ} {c : Fin n → Fin n → H}
  [Module R (P₀.rows c)] [IsScalarTower R S (P₀.rows c)] {ι : Type u} [Fintype ι]

variable (R) in
/-- The coordinates in `z` of a modification bounded by `m`: those of the sections that `f` sends
into the multiples by `Iᵐ` of the sections of the modification. -/
def IsModificationCoords (I : Ideal S) (f : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) P₀ P)
    (z : ι → P₀.rows c) (m : ℕ) (N : Submodule R (ι → R)) : Prop :=
  ∃ (Q : AffineTorsor k H S) (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) Q P),
    (I ^ m) • g.rowsImage c ≤ f.rowsImage c ∧ (I ^ m) • f.rowsImage c ≤ g.rowsImage c ∧
      N = latticeCoords R z (((I ^ m) • g.rowsImage c).comap
        ((f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype))

variable {I : Ideal S} {f : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) P₀ P}
  {z : ι → P₀.rows c} {m : ℕ} {N : Submodule R (ι → R)}

omit [Algebra R S] [Module R (P₀.rows c)] [IsScalarTower R S (P₀.rows c)] in
/-- The lattice of a bounded modification contains the multiples by `I²ᵐ`. -/
theorem smul_top_le_comap {Λ : Submodule S (Fin n → P)}
    (hle : (I ^ m) • f.rowsImage c ≤ Λ) :
    (I ^ (2 * m)) • (⊤ : Submodule S (P₀.rows c)) ≤ ((I ^ m) • Λ).comap
      ((f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype) := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'', two_mul, pow_add, Submodule.mul_smul]
  refine Submodule.smul_mono le_rfl ((Submodule.smul_mono le_rfl ?_).trans hle)
  rintro _ ⟨w, -, rfl⟩
  exact Submodule.mem_map_of_mem w.2

variable (hI : IsBandIdeal R K I)

include hI in
omit [Module R (P₀.rows c)] [IsScalarTower R S (P₀.rows c)] in
/-- The lattice of a bounded modification is finite projective. -/
theorem projective_comap_smul (hc : FDComod.IsComatrix (k := k) c) {Q : AffineTorsor k H S}
    (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) Q P)
    (hle : (I ^ m) • g.rowsImage c ≤ f.rowsImage c) :
    Module.Projective S (((I ^ m) • g.rowsImage c).comap
        ((f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype)) ∧
      Module.Finite S (((I ^ m) • g.rowsImage c).comap
        ((f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype)) := by
  classical
  set F := (f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype with hF
  have hFinj : Function.Injective F := fun v w h => Subtype.ext (funext fun i =>
    f.injective_toAlgHom hI.injective (congrFun h i))
  set L := ((I ^ m) • g.rowsImage c).comap F
  set Λ := g.rowsImage c with hΛ
  have hQp := Q.isTorsor.projective_equivariantRows hc
  have hQf := Q.isTorsor.finite_equivariantRows hc
  have eQ : Q.isAlgebraCoaction.equivariantRows c Q.isTorsor.isInvariantOver ≃ₗ[S] Λ :=
    Submodule.equivMapOfInjective (g.toBaseAlgHom.toLinearMap.compLeft (Fin n))
      (fun v w h => funext fun i => g.injective_toAlgHom hI.injective (congrFun h i)) _
  have : Module.Projective S Λ := .of_equiv eQ
  have : Module.Finite S Λ := .equiv eQ
  obtain ⟨r, t, q, ht, hq, h1⟩ := hI.exists_inverse_family m
  have hmem : ∀ (j : Fin r) (v : L), q j • F v ∈ Λ := fun j v => by
    refine Submodule.smul_induction_on (p := fun w => q j • w ∈ Λ) v.2 (fun s hs w hw => ?_)
      fun a b ha hb => by rw [smul_add]; exact add_mem ha hb
    obtain ⟨x, hx⟩ := hq j s hs
    rw [← algebraMap_smul K s, smul_smul, mul_comm, ← hx, algebraMap_smul]
    exact Λ.smul_mem _ hw
  let α : L →ₗ[S] Fin r → Λ := LinearMap.pi fun j =>
    ((q j • LinearMap.id (R := S) (M := Fin n → P)) ∘ₗ F ∘ₗ L.subtype).codRestrict Λ (hmem j)
  have hrange : ∀ w : Fin r → Λ, ∑ j, t j • (w j : Fin n → P) ∈ (I ^ m) • Λ := fun w =>
    sum_mem fun j _ => Submodule.smul_mem_smul (ht j) (w j).2
  choose back hback using fun (w : Fin r → Λ) => show ∃ v : P₀.rows c,
      F v = ∑ j, t j • (w j : Fin n → P) by
    obtain ⟨u, hu, hu'⟩ := hle (hrange w)
    exact ⟨⟨u, hu⟩, hu'⟩
  let β : (Fin r → Λ) →ₗ[S] L :=
    { toFun := fun w => ⟨back w, show F (back w) ∈ _ from (hback w).symm ▸ hrange w⟩
      map_add' := fun a b => Subtype.ext (hFinj (by
        simp [hback, smul_add, Finset.sum_add_distrib]))
      map_smul' := fun s a => Subtype.ext (hFinj (by
        simp [hback, Finset.smul_sum, smul_comm s])) }
  have hβα : β ∘ₗ α = LinearMap.id := LinearMap.ext fun v => Subtype.ext (hFinj (by
    show F (back (α v)) = F v
    rw [hback]
    show ∑ j, t j • q j • F v = F v
    simp only [← algebraMap_smul K (t _), smul_smul, ← Finset.sum_smul, h1, one_smul]))
  have : Module.Projective S (Fin r → Λ) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype S (Fin r) fun _ => Λ)
  exact ⟨Module.Projective.of_split α β hβα,
    Module.Finite.of_surjective β fun x => ⟨α x, LinearMap.congr_fun hβα x⟩⟩

include hI in
/-- The quotient by the coordinates of a modification is finite projective. -/
theorem IsModificationCoords.projective_quotient (hc : FDComod.IsComatrix (k := k) c)
    (hz : ∀ v : P₀.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (I ^ (2 * m)) • (⊤ : Submodule S (P₀.rows c)))
    (hN : IsModificationCoords R I f z m N) : Module.Projective R ((ι → R) ⧸ N) := by
  obtain ⟨Q, g, h1, h2, rfl⟩ := hN
  obtain ⟨_, _⟩ := projective_comap_smul (f := f) hI hc g h1
  have := P₀.isTorsor.projective_equivariantRows hc
  have := P₀.isTorsor.finite_equivariantRows hc
  have : Module.Projective S (P₀.rows c) := ‹_›
  have : Module.Finite S (P₀.rows c) := ‹_›
  obtain ⟨_, _⟩ := hI.quotient_of_projective (e := 2 * m) (E := P₀.rows c)
    (L := ((I ^ m) • g.rowsImage c).comap
      ((f.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀.rows c).subtype))
    fun t ht v => smul_top_le_comap h2 (Submodule.smul_mem_smul ht Submodule.mem_top)
  exact .of_equiv (latticeCoordsQuotientEquiv hz (smul_top_le_comap h2)).symm

include hI in
/-- **Bounded modifications with the coordinates of a given lattice form a closed part of the
parameters.** -/
theorem exists_ideal_isModificationCoords (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hz : ∀ v : P₀.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (I ^ (2 * m)) • (⊤ : Submodule S (P₀.rows c)))
    {L : Submodule S (P₀.rows c)} (hL : (I ^ (2 * m)) • ⊤ ≤ L)
    [Module.Projective R ((ι → R) ⧸ latticeCoords R z L)] :
    ∃ 𝔞 : Ideal R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra R' S'] [Algebra R S'] [Algebra k S'] [Algebra k K'] [Algebra S' K']
      [IsScalarTower k S' K'] [Algebra S S']
      (P₀' : AffineTorsor k H S') (P' : AffineTorsor k H K') [Algebra S' P']
      [IsScalarTower S' K' P']
      [Module R' (P₀'.rows c)] [IsScalarTower R' S' (P₀'.rows c)]
      [Module R (P₀'.rows c)] [IsScalarTower R R' (P₀'.rows c)]
      (I' : Ideal S') (φ : S →ₐ[R] S') (σ : S →ₐ[k] S') (ψ : K →ₐ[k] K')
      (f' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S' K') P₀' P')
      (G₀ : AffineTorsor.Hom σ P₀ P₀') (G : AffineTorsor.Hom ψ P P')
      (φE : P₀.rows c →ₗ[R] P₀'.rows c),
      IsBandIdeal R' K' I' → I.map (algebraMap S S') = I' →
      (∀ s, φ s = algebraMap S S' s) → (∀ s, σ s = algebraMap S S' s) →
      (∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) →
      (∀ a, f'.toAlgHom (G₀.toAlgHom a) = G.toAlgHom (f.toAlgHom a)) →
      (∀ v, φE v = G₀.mapRows v) →
      IsQuotientChange (B := R') (I ^ (2 * m)) (I' ^ (2 * m)) φ φE →
      (∀ (e : ℕ), ∃ θ : R' ⊗[R] (S ⧸ I ^ e) →+ S' ⧸ I' ^ e, Function.Injective θ ∧
        ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap S S' s)) →
      (IsModificationCoords R' I' f' (φE ∘ z) m
          (extendSubmodule R' (latticeCoords R z L)) ↔
        𝔞 ≤ RingHom.ker (algebraMap R R')) := by
  classical
  let _ : Algebra k P.A := P.algebra
  have : IsScalarTower k S P.A := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S K P.A, ← IsScalarTower.algebraMap_apply k S K,
      ← IsScalarTower.algebraMap_apply k K P.A]
  have := P₀.isTorsor.projective_equivariantRows hc
  have := P₀.isTorsor.finite_equivariantRows hc
  have : Module.Projective S (P₀.rows c) := ‹_›
  have : Module.Finite S (P₀.rows c) := ‹_›
  let eQ := latticeCoordsQuotientEquiv hz hL
  have : Module.Projective R (P₀.rows c ⧸ L) := .of_equiv eQ
  have : Module.Finite R (P₀.rows c ⧸ L) := .equiv eQ
  obtain ⟨_, _⟩ := hI.projective_of_quotient (e := 2 * m) (L := L)
    fun t ht v => hL (Submodule.smul_mem_smul ht Submodule.mem_top)
  obtain ⟨r₂, t₂, q₂, ht₂, -, h1₂⟩ := hI.exists_inverse_family (2 * m)
  obtain ⟨l, e, ψv, hspan, hψ, hres, hpair⟩ := f.exists_resolution_of_lattice hc (L := L) h1₂
    fun j v => hL (Submodule.smul_mem_smul (ht₂ j) Submodule.mem_top)
  obtain ⟨r, t, q, ht, hq, h1⟩ := hI.exists_inverse_family m
  let gen : Fin (l * r) → Fin n → P := fun a =>
    q (finProdFinEquiv.symm a).2 • (f.mapRows (e (finProdFinEquiv.symm a).1) : Fin n → P)
  let cogen : Fin (l * r) → Fin n → P := fun a =>
    t (finProdFinEquiv.symm a).2 • ψv (finProdFinEquiv.symm a).1
  let mon := Submonoid.closure (Set.range (fun p : Fin (l * r) × Fin n => gen p.1 p.2) ∪
    Set.range fun p : Fin (l * r) × Fin n => cogen p.1 p.2)
  have hx : ∀ w : mon, ∃ x : K, algebraMap K P x = P.coaction.reynolds μ (w : P.A) := fun w => by
    obtain ⟨x, hx⟩ := P.isTorsor.mem_range_algebraMap (P.coaction.reynolds_mem_invariants hμ _)
    exact ⟨x, hx⟩
  choose x hx using hx
  choose 𝔟 h𝔟 using fun w => hI.exists_ideal_mem_range_iff (x w)
  refine ⟨⨆ w, 𝔟 w, fun R' S' K' _ _ _ _ _ _ _ _ _ _ _ P₀' P' _ _ _ _ _ _ I' φ σ ψK f' G₀ G φE
    hI' hmapI hφ hσ hψK hfG hφE hQC hθ => ?_⟩
  have : IsScalarTower k S' P'.A := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S' K' P'.A, ← IsScalarTower.algebraMap_apply k S' K',
      ← IsScalarTower.algebraMap_apply k K' P'.A]
  have hGS : ∀ s, G.toAlgHom (algebraMap S P.A s) = algebraMap S' P'.A (algebraMap S S' s) :=
    fun s => by
      rw [IsScalarTower.algebraMap_apply S K P.A, G.map_algebraMap, hψK,
        ← IsScalarTower.algebraMap_apply S' K' P'.A]
  -- the frame after the change of parameters
  have hq' : ∀ j, ∀ s ∈ I' ^ m, algebraMap S' K' s * ψK (q j) ∈ (algebraMap S' K').range := by
    intro j s hs
    rw [← hmapI, ← Ideal.map_pow] at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨s, hs, rfl⟩ := hs
      obtain ⟨y, hy⟩ := hq j s hs
      exact ⟨algebraMap S S' y, by rw [← hψK, ← hψK, ← map_mul, hy]⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
    | smul b a _ ha => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem ⟨b, rfl⟩ ha
  have ht' : ∀ j, algebraMap S S' (t j) ∈ I' ^ m := fun j => by
    rw [← hmapI, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (ht j)
  have h1' : ∑ j, algebraMap S' K' (algebraMap S S' (t j)) * ψK (q j) = 1 := by
    simp only [← hψK, ← map_mul, ← map_sum, h1, map_one]
  obtain ⟨v, φv, hv, hφv, hv₁, hφv₁, hres', hpair', hmem⟩ :=
    AffineTorsor.exists_frame_of_inverse (J := I' ^ m) (P := P') (c := c) ht' hq' h1'
      (e := fun a => (f'.mapRows (φE (e a)) : Fin n → P'.A))
      (ψ := fun a => G.toAlgHom ∘ ψv a) (fun a => (f'.mapRows _).2)
      (fun a => G.comp_mem_rows (hψ a))
      (fun i j => by
        simp only [Function.comp_apply, hφE]
        show ∑ a, G.toAlgHom (ψv a i) * f'.toAlgHom (G₀.toAlgHom ((e a : Fin n → P₀.A) j)) = _
        simp only [hfG, ← map_mul, ← map_sum]
        refine (congrArg G.toAlgHom (hres i j)).trans ?_
        split_ifs <;> simp)
      (fun a b => by
        obtain ⟨y, hy⟩ := hpair a b
        refine ⟨algebraMap S S' y, ?_⟩
        simp only [Function.comp_apply, hφE]
        show _ = ∑ i, G.toAlgHom (ψv a i) * f'.toAlgHom (G₀.toAlgHom ((e b : Fin n → P₀.A) i))
        simp only [hfG, ← map_mul, ← map_sum, ← hGS, hy]
        rfl)
  have hvG : ∀ a, v a = G.toAlgHom ∘ gen a := fun a => by
    rw [hv, hφE]
    refine funext fun i => ?_
    show ψK (q _) • f'.toAlgHom (G₀.toAlgHom _) = G.toAlgHom (q _ • f.toAlgHom _)
    rw [hfG, Algebra.smul_def, Algebra.smul_def, map_mul, G.map_algebraMap]
  have hφG : ∀ a, φv a = G.toAlgHom ∘ cogen a := fun a => by
    rw [hφv]
    refine funext fun i => ?_
    show algebraMap S S' (t _) • G.toAlgHom _ = G.toAlgHom (t _ • ψv _ i)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hGS]
  -- the lattice after the change of parameters
  set F' := (f'.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (P₀'.rows c).subtype with hF'
  have hF'inj : Function.Injective F' := fun v w h => Subtype.ext (funext fun i =>
    f'.injective_toAlgHom hI'.injective (congrFun h i))
  set L' := Submodule.span S' (Set.range fun a => φE (e a))
  have hFL : L'.map F' = Submodule.span S' (Set.range fun a => (f'.mapRows (φE (e a)) :
      Fin n → P'.A)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hL' : Submodule.span S' (φE '' L) = L' := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hspan] at hw
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hw
      rw [map_sum]
      refine sum_mem fun b _ => ?_
      rw [hQC.map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨e a, hspan ▸ Submodule.subset_span ⟨a, rfl⟩, rfl⟩
  have hJL' : (I' ^ (2 * m)) • (⊤ : Submodule S' (P₀'.rows c)) ≤ L' := by
    rw [← hQC.span_range, ← hQC.map_ideal, Ideal.map, Submodule.span_smul_span, ← hL']
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact Submodule.subset_span
      ⟨_, hL (Submodule.smul_mem_smul hs Submodule.mem_top), hQC.map_smul s w⟩
  have hcoords : extendSubmodule R' (latticeCoords R z L) = latticeCoords R' (φE ∘ z) L' := by
    rw [← hQC.latticeCoords_span hz hL, hL', sup_eq_left.2 hJL']
  have hz' := fun v' => hQC.exists_sub_mem hz v'
  have hspanv : ∀ w, w ∈ Submodule.span S' (Set.range v) ↔
      ∀ s ∈ I' ^ m, s • w ∈ L'.map F' := fun w => by rw [hFL]; exact hmem w
  -- the modification is determined by the lattice
  have key : IsModificationCoords R' I' f' (φE ∘ z) m (extendSubmodule R' (latticeCoords R z L)) ↔
      ∃ (Q : AffineTorsor k H S') (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k S' K') Q P'),
        g.rowsImage c = Submodule.span S' (Set.range v) := by
    constructor
    · rintro ⟨Q, g, hg1, hg2, hN⟩
      refine ⟨Q, g, ?_⟩
      have hLeq : ((I' ^ m) • g.rowsImage c).comap F' = L' :=
        le_antisymm (le_of_latticeCoords_le hz' (smul_top_le_comap hg2) hJL'
            (hN.symm.trans hcoords).le)
          (le_of_latticeCoords_le hz' hJL' (smul_top_le_comap hg2) (hN.symm.trans hcoords).ge)
      ext w
      rw [hspanv, ← hLeq, Submodule.map_comap_eq]
      constructor
      · intro hw s hs
        have h := Submodule.smul_mem_smul (N := g.rowsImage c) hs hw
        obtain ⟨u, hu, hu'⟩ := hg1 h
        exact ⟨⟨⟨u, hu⟩, hu'⟩, h⟩
      · intro hw
        rw [← one_smul K' w, ← h1', Finset.sum_smul]
        refine sum_mem fun j _ => ?_
        rw [mul_comm, mul_smul, algebraMap_smul]
        refine Submodule.smul_induction_on (p := fun u => ψK (q j) • u ∈ g.rowsImage c)
          (hw _ (ht' j)).2 (fun s hs u hu => ?_) fun a b ha hb => by
            rw [smul_add]; exact add_mem ha hb
        obtain ⟨y, hy⟩ := hq' j s hs
        rw [← algebraMap_smul K' s, smul_smul, mul_comm, ← hy, algebraMap_smul]
        exact Submodule.smul_mem _ _ hu
    · rintro ⟨Q, g, hg⟩
      have hle : (I' ^ m) • g.rowsImage c ≤ L'.map F' :=
        Submodule.smul_le.2 fun s hs w hw => (hspanv w).1 (hg ▸ hw) s hs
      refine ⟨Q, g, hle.trans (Submodule.map_le_iff_le_comap.2 fun w _ => ?_), ?_, ?_⟩
      · exact Submodule.mem_map_of_mem w.2
      · refine Submodule.smul_le.2 fun s hs w hw => hg ▸ (hspanv _).2 fun s' hs' => ?_
        obtain ⟨u, hu, rfl⟩ := hw
        refine ⟨(s' * s) • (⟨u, hu⟩ : P₀'.rows c), hJL' (Submodule.smul_mem_smul ?_ trivial), ?_⟩
        · rw [two_mul, pow_add]
          exact Ideal.mul_mem_mul hs' hs
        · rw [map_smul, mul_smul]
          rfl
      · rw [hcoords]
        refine congrArg (latticeCoords R' (φE ∘ z)) (le_antisymm (fun w hw => ?_) fun w hw => ?_)
        · refine Submodule.mem_comap.2 (show F' w ∈ _ from ?_)
          have hw' : F' w ∈ L'.map F' := Submodule.mem_map_of_mem hw
          rw [← one_smul K' (F' w), ← h1', Finset.sum_smul]
          refine sum_mem fun j _ => ?_
          rw [mul_smul, algebraMap_smul]
          refine Submodule.smul_mem_smul (ht' j) (hg ▸ (hspanv _).2 fun s hs => ?_)
          obtain ⟨y, hy⟩ := hq' j s hs
          rw [← algebraMap_smul K' s, smul_smul, ← hy, algebraMap_smul]
          exact Submodule.smul_mem _ _ hw'
        · obtain ⟨u, hu, huw⟩ := hle hw
          exact hF'inj huw ▸ hu
  rw [key, AffineTorsor.exists_rowsImage_eq_span_iff hI'.injective hc htop hμ hv₁ hφv₁ hres' hpair',
    iSup_le_iff]
  have hset : Submonoid.closure (Set.range (fun p : Fin (l * r) × Fin n => v p.1 p.2) ∪
      Set.range fun p : Fin (l * r) × Fin n => φv p.1 p.2) = mon.map G.toAlgHom := by
    rw [MonoidHom.map_mclosure, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    simp only [hvG, hφG, Function.comp_def]
  have hinj : Function.Injective (algebraMap K' P'.A) := by
    have := P'.isTorsor.faithfullyFlat
    exact FaithfulSMul.algebraMap_injective K' P'.A
  have hiff : ∀ w : mon, P'.coaction.reynolds μ (G.toAlgHom w) ∈ (algebraMap S' P'.A).range ↔
      𝔟 w ≤ RingHom.ker (algebraMap R R') := fun w => by
    rw [← h𝔟 w R' S' K' I' ψK.toRingHom hI' hmapI hψK hθ]
    have hR : P'.coaction.reynolds μ (G.toAlgHom w) = algebraMap K' P'.A (ψK (x w)) := by
      rw [← G.map_algebraMap, hx]
      rw [reynolds_apply, reynolds_apply, ← AlgHom.toLinearMap_apply G.toAlgHom,
        ← G.isEquivariant.apply]
      exact (rid_lTensor_rTensor ..).trans rfl
    rw [hR]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hinj ((IsScalarTower.algebraMap_apply S' K' P'.A y).symm.trans hy)⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [IsScalarTower.algebraMap_apply S' K' P'.A, hy]; rfl⟩
  constructor
  · intro hall w
    exact (hiff w).1 (hall _ (hset ▸ Submonoid.mem_map_of_mem _ w.2))
  · intro hall w hw
    rw [hset] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact (hiff ⟨u, hu⟩).2 (hall ⟨u, hu⟩)

end BeilinsonDrinfeldGrassmannian
