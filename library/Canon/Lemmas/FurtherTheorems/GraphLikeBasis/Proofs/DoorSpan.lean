/-
The span of the vectors at one coloured point from maps of lollipops round a hole.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorValues
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RingPolynomial
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SpanOfMaps

/-!
# Spanning sets from lollipops round a hole

Lower lollipops are linear maps from the vectors at one coloured point to those of a surface with
one handle more, upper lollipops with rings are linear maps back, and the composites are given by
diagrams at the point.  If a lattice of the surface with the handle is spanned by the images of
vectors at the point under the maps of new loops, then these vectors span the lattice at the point.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsDoorMap`: linear maps with the values of a lower lollipop.
* `FurtherTheorems.GraphLikeBasis.loopMap`: the map of a new loop.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_range_eq_of_isDoorMap`
-/

noncomputable section

open CategoryTheory Polynomial Set Submodule
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (basis diagram petalBand)

namespace FurtherTheorems.GraphLikeBasis

variable {m : ℕ} {A : ℂˣ} {δ : ℂ} {e : ℕ} {V : ℕ → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module ℂ (V c)] {V' W : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
  (N : ∀ b, ℂ[X] → (TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) → V' →ₗ[ℂ] W)
  (S : ∀ c, (TLCat.of δ c ⟶ TLCat.of δ (e + e)) →ₗ[ℂ] V c →ₗ[ℂ] W)

/-- The polynomial `q` vanishes at the values of the rings round the nontrivial colours in `k`
strands, and the closures of `k` strands are not degenerate. -/
def IsRowPolynomial (A : ℂˣ) (δ : ℂ) (k : ℕ) (q : ℂ[X]) : Prop :=
  rootPoly A k ∣ q ∧ IsUnit (Canon.TL.gramMatrix δ k).det

/-- The linear map `t` is that of a lower lollipop with `a` petals: the maps `N` of the upper ones
with `b` petals and rings make of it the band of the petals between the diagrams. -/
def IsDoorMap (A : ℂˣ) (a : ℕ) {c : ℕ} (g : TLCat.of δ c ⟶ TLCat.of δ (petalSize ![a]))
    (t : V c →ₗ[ℂ] V') : Prop :=
  ∀ b q h, IsRowPolynomial A δ (a + b) q → ∀ x,
    N b q h (t x) = q.eval δ • S c (g ≫ petalBand δ ![a] ![b] ≫ h) x

variable {N S}

/-- Combinations of such maps. -/
theorem IsDoorMap.sum {ι : Type*} {s : Finset ι} {a c : ℕ}
    {g : ι → (TLCat.of δ c ⟶ TLCat.of δ (petalSize ![a]))} {t : ι → V c →ₗ[ℂ] V'}
    (h : ∀ i ∈ s, IsDoorMap N S A a (g i) (t i)) (r : ι → ℂ) :
    IsDoorMap N S A a (∑ i ∈ s, r i • g i) (∑ i ∈ s, r i • t i) := fun b q h' hq x => by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Preadditive.sum_comp,
    Linear.smul_comp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi b q h' hq x, smul_comm]

/-- If all diagrams give such maps, so do all morphisms. -/
theorem exists_isDoorMap {a c : ℕ}
    (h : ∀ P : PlanarMatching c (petalSize ![a]), ∃ t : V c →ₗ[ℂ] V',
      IsDoorMap N S A a (diagram δ P) t) (g : TLCat.of δ c ⟶ TLCat.of δ (petalSize ![a])) :
    ∃ t : V c →ₗ[ℂ] V', IsDoorMap N S A a g t := by
  choose t ht using h
  refine ⟨_, (?_ : ∑ P, (basis δ _ _).repr g P • diagram δ P = g) ▸
    IsDoorMap.sum (fun P _ => ht P) fun P => (basis δ _ _).repr g P⟩
  exact (basis δ _ _).sum_repr g

section Loop

variable {X : Type*} [Fintype X] (r : X → ℂ)

/-- The map of a new loop with `c` lines, weighted by `r`, and with `j` circles `z + 2` round the
hole, where `t D n` is the map of the diagram `D` and `n` circles. -/
def loopMap {U : Type*} [AddCommGroup U] [Module ℂ U] (t : X → ℕ → U →ₗ[ℂ] V') (A : ℂˣ) (c j : ℕ) :
    U →ₗ[ℂ] V' :=
  (1 - (A : ℂ) ^ 2)⁻¹ ^ (c + j) • ∑ D, ∑ s : Finset (Fin j), (2 ^ sᶜ.card * r D) • t D s.card

variable {r} {c : ℕ} {t : X → ℕ → V (c + c) →ₗ[ℂ] V'}
  {Y : X → ∀ n, TLCat.of δ (c + c) ⟶ TLCat.of δ (petalSize ![c + n])}
  (ht : ∀ D n, IsDoorMap N S A (c + n) (Y D n) (t D n)) {j b : ℕ} {q : ℂ[X]}
include ht

/-- The upper lollipops on a new loop. -/
theorem apply_loopMap (hq : ∀ n ≤ j, IsRowPolynomial A δ (c + n + b) q)
    (g : TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) (x : V (c + c)) :
    N b q g (loopMap r t A c j x) = ((1 - (A : ℂ) ^ 2)⁻¹ ^ (c + j) * q.eval δ) •
      ∑ D, ∑ s : Finset (Fin j), (2 ^ sᶜ.card * r D) •
        S (c + c) (Y D s.card ≫ petalBand δ ![c + s.card] ![b] ≫ g) x := by
  rw [loopMap]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, mul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun s _ => ?_
  rw [ht D s.card b q g (hq _ (by simpa using s.card_le_univ))]
  simp only [smul_smul]
  congr 1
  ring

/-- If nothing passes the diagrams, they kill the loop. -/
theorem apply_loopMap_eq_zero (hq : ∀ n ≤ j, IsRowPolynomial A δ (c + n + b) q)
    (hY : ∀ D n (g : _ ⟶ TLCat.of δ (e + e)), S (c + c) (Y D n ≫ g) = 0)
    (g : TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) (x : V (c + c)) :
    N b q g (loopMap r t A c j x) = 0 := by
  rw [apply_loopMap ht hq]
  simp [hY]

/-- If the diagrams act by scalars, the loop gives a multiple of the strands. -/
theorem exists_apply_loopMap_eq (hq : ∀ n ≤ j, IsRowPolynomial A δ (c + n + b) q)
    {z : (TLCat.of δ (c + c) ⟶ TLCat.of δ (e + e)) → ℂ} {π : V (c + c) →ₗ[ℂ] W}
    (hS : ∀ g x, S (c + c) g x = z g • π x)
    (g : TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) :
    ∃ w : ℂ, ∀ x, N b q g (loopMap r t A c j x) = w • π x :=
  ⟨(1 - (A : ℂ) ^ 2)⁻¹ ^ (c + j) * q.eval δ * ∑ D, ∑ s : Finset (Fin j), 2 ^ sᶜ.card * r D *
    z (Y D s.card ≫ petalBand δ ![c + s.card] ![b] ≫ g), fun x => by
      simp only [apply_loopMap ht hq, hS, smul_smul, ← Finset.sum_smul]⟩

/-- A loop without circles, in which one diagram counts only. -/
theorem apply_loopMap_zero (hq : IsRowPolynomial A δ (c + b) q) {x₀ : X} (hr : r x₀ = 1)
    (hY : ∀ D ≠ x₀, ∀ g : _ ⟶ TLCat.of δ (e + e), Y D 0 ≫ g = 0)
    (g : TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) (x : V (c + c)) :
    N b q g (loopMap r t A c 0 x) = ((1 - (A : ℂ) ^ 2)⁻¹ ^ c * q.eval δ) •
      S (c + c) (Y x₀ 0 ≫ petalBand δ ![c] ![b] ≫ g) x := by
  rw [apply_loopMap ht fun n hn => by rwa [Nat.le_zero.1 hn]]
  refine congrArg (_ • ·) ((Finset.sum_eq_single x₀ (fun D _ hD => ?_) (by simp)).trans ?_)
  · rw [Fintype.sum_unique]
    exact (congrArg (fun g => _ • S _ g x) (hY D hD _)).trans (by simp)
  · rw [Fintype.sum_unique, hr]
    exact (congrArg (· • _) (by simp [Finset.eq_empty_of_isEmpty])).trans (one_smul _ _)

end Loop

/-- One petal of colour `e` has `e + e` legs. -/
theorem petalSize_single (e : ℕ) : e + e = petalSize ![e] := by
  simp [petalSize]

/-- The legs of one petal of colour `e`, as an object of the Temperley-Lieb category. -/
theorem of_petalSize (δ : ℂ) (e : ℕ) : TLCat.of δ (e + e) = TLCat.of δ (petalSize ![e]) :=
  congrArg _ (petalSize_single e)

/-- The coefficient of the straight strands does not depend on the name of their number. -/
theorem repr_eqToHom_comp {n k : ℕ} (h : n = k) (g : TLCat.of δ k ⟶ TLCat.of δ k) :
    (basis δ n n).repr (eqToHom (congrArg (TLCat.of δ) h) ≫ g ≫
      eqToHom (congrArg (TLCat.of δ) h.symm)) (PlanarMatching.id n) =
        (basis δ k k).repr g (PlanarMatching.id k) := by
  subst h
  simp

/-- **Separating diagrams.**  For the colours `b` of a loop from `e` on, below `m`, there are
diagrams of both kinds of lollipops which give zero for different colours, and the straight strands
a coefficient for equal ones. -/
theorem exists_separatingDiagrams (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (e : ℕ) :
    ∃ (P : ∀ b, TLCat.of δ (e + e) ⟶ TLCat.of δ (petalSize ![b]))
      (R : ∀ b, TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)), ∀ b, e ≤ b → b < m →
        (basis δ _ _).repr (P b ≫ petalBand δ ![b] ![b] ≫ R b) (PlanarMatching.id _) ≠ 0 ∧
        ∀ b', e ≤ b' → b' < m → b' ≠ b → P b ≫ petalBand δ ![b] ![b'] ≫ R b' = 0 := by
  obtain ⟨cP, cR, s, hs, hs'⟩ := WRT.exists_sectorCoefficients hm hA hδ
  have key : ∀ b b', (∑ P, cP b (e + e) P • diagram δ P) ≫ petalBand δ ![b] ![b'] ≫
      (∑ R, cR b' (e + e) R • diagram δ R) = ∑ P, ∑ R, (cP b (e + e) P * cR b' (e + e) R) •
        (diagram δ P ≫ petalBand δ ![b] ![b'] ≫ diagram δ R) := fun b b' => by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      Finset.smul_sum, smul_smul, mul_comm (cR _ _ _)]
    exact Finset.sum_comm
  have hev : ∀ b, e ≤ b → Even (e + e) ∧ e + e ≤ 2 * b := fun b hb => ⟨⟨e, rfl⟩, by omega⟩
  refine ⟨fun b => ∑ P, cP b (e + e) P • diagram δ P, fun b => ∑ R, cR b (e + e) R • diagram δ R,
    fun b hb hbm => ⟨?_, fun b' hb' hbm' h => ?_⟩⟩
  · obtain ⟨h0, h⟩ := hs b (e + e) hbm (hev b hb)
    rw [key, h.trans (congrArg (s b (e + e) • ·) ((basis δ _ _).sum_repr _)), map_smul,
      Finsupp.smul_apply, WRT.idempotent_repr_id hm hA hδ (by omega), smul_eq_mul, mul_one]
    exact h0
  · rw [key]
    exact hs' b _ b' _ hbm hbm' (hev b hb) (hev b' hb') (.inl h.symm)

/-- **Spanning sets from lollipops round a hole.**  The lattice `L'` of the surface with the handle
has the vectors `b`, images of the vectors `x c σ` under the maps of the new loops with `2 c` lines
at the point.  The map `π` gives the vectors at the point of colour `2 e`. -/
theorem span_range_eq_of_isDoorMap {e : Fin m}
    {N : ∀ b, ℂ[X] → (TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) → V' →ₗ[ℂ] W}
    {S : ∀ c, (TLCat.of δ c ⟶ TLCat.of δ (e + e)) →ₗ[ℂ] V c →ₗ[ℂ] W} [hp : Fact (2 * m + 1).Prime]
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {O : Subring ℂ} (hAO : (A : ℂ) ∈ O)
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {π : V (e + e) →ₗ[ℂ] W}
    (hπ : Function.Surjective π) (hS : ∀ c : ℕ, c < (e : ℕ) + e → S c = 0)
    (hS' : ∀ g x, S (e + e) g x = (basis δ _ _).repr g (PlanarMatching.id _) • π x)
    {κ : Type*} {L' : Submodule O V'} {b : κ → V'} (hb : span O (range b) = L')
    (htop : span ℂ (range b) = ⊤) {I : Fin m → Type*} (f : ∀ c, I c → Fin (m - c) → κ)
    (hf : ∀ k, ∃ c σ j, f c σ j = k) {x : ∀ c, I c → V (c + c)} {X : Fin m → Type*}
    [∀ c, Fintype (X c)] {r : ∀ c, X c → ℂ} {x₀ : X e} (hr : r e x₀ = 1)
    {t : ∀ c : Fin m, X c → ℕ → V (c + c) →ₗ[ℂ] V'}
    {Y : ∀ c : Fin m, X c → ∀ n, TLCat.of δ (c + c) ⟶ TLCat.of δ (petalSize ![(c : ℕ) + n])}
    (ht : ∀ (c : Fin m) D n, IsDoorMap N S A (c + n) (Y c D n) (t c D n))
    (hY : ∀ c : Fin m, e < c → ∀ D n (g : _ ⟶ TLCat.of δ (e + e)), Y c D n ≫ g = 0)
    (hY₀ : ∀ D ≠ x₀, ∀ g : _ ⟶ TLCat.of δ (e + e), Y e D 0 ≫ g = 0)
    (hY₁ : ∀ g : _ ⟶ TLCat.of δ (e + e),
      (basis δ _ _).repr (Y e x₀ 0 ≫ g) (PlanarMatching.id _) =
        (basis δ _ _).repr (eqToHom (of_petalSize δ e) ≫ g) (PlanarMatching.id _))
    (hbt : ∀ (c : Fin m) σ (j : Fin (m - c)),
      b (f c σ j) = loopMap (r c) (t c) A c j (x c σ))
    (hsep : ∀ a (g : TLCat.of δ (e + e) ⟶ TLCat.of δ (petalSize ![a])),
      ∃ t : V (e + e) →ₗ[ℂ] V', IsDoorMap N S A a g t)
    {L : Submodule O W}
    (hL : ∀ q ∈ span O (range fun j : ℕ => Canon.BHMVPlanar.vColour A ^ j), ∀ y ∈ L',
      N e q (eqToHom (of_petalSize δ e).symm) y ∈ L)
    {G : Set W} (hG : span O G = L)
    (hy : ∀ w ∈ G, ∃ y ∈ L', ∀ b q g, IsRowPolynomial A δ (e + b) q → N b q g y =
      ((1 - (A : ℂ) ^ 2)⁻¹ ^ (e : ℕ) * q.eval δ * (basis δ _ _).repr
        (eqToHom (of_petalSize δ e) ≫ petalBand δ ![e] ![b] ≫ g) (PlanarMatching.id _)) • w) :
    span O (range fun σ => π (x e σ)) = L := by
  have he := e.2
  have hm : 1 ≤ m := by omega
  have hδ' : δ = -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := hδ.trans (neg_add' _ _).symm
  obtain ⟨hQ, hQ0⟩ := WRT.sectorPolynomial_spec hm hA hδ'
  obtain ⟨-, -, -, hdet⟩ := Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ'
  obtain ⟨P, R, hPR⟩ := exists_separatingDiagrams hm hA hδ' e
  obtain ⟨q₀, hq₀, hq₀O, u₀, hu₀⟩ := exists_ringPolynomial hA hAO hδ he
  obtain ⟨u₁, hu₁⟩ := exists_unit_eq_repr_petalBand_id hA hAO hδ he
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  -- the value on the loop without circles
  have h₀ : ∀ x b' q g, IsRowPolynomial A δ (e + b') q → N b' q g (loopMap (r e) (t e) A e 0 x) =
      ((1 - (A : ℂ) ^ 2)⁻¹ ^ (e : ℕ) * q.eval δ *
        (basis δ _ _).repr (eqToHom (of_petalSize δ e) ≫ petalBand δ ![e] ![b'] ≫ g)
          (PlanarMatching.id _)) • π x := fun x b' q g hq => by
    refine (apply_loopMap_zero (ht e) hq hr hY₀ g x).trans ?_
    rw [hS', smul_smul]
    exact congrArg (fun z => (_ * z) • π x) (hY₁ _)
  have hdvd : ∀ (c : Fin m) (j : Fin (m - c)) (j' : Fin (m - e)), ∀ n ≤ (j : ℕ),
      IsRowPolynomial A δ (c + n + (e + j')) (WRT.sectorPolynomial A m) := fun c j j' n hn =>
    ⟨hQ _ (by omega), hdet _ (by omega)⟩
  let N' (j : Fin (m - e)) : V' →ₗ[ℂ] W := N (e + j) (WRT.sectorPolynomial A m) (R (e + j))
  choose B hB using fun j j' : Fin (m - e) =>
    exists_apply_loopMap_eq (r := r e) (ht e) (hdvd e j' j) hS' (R (e + j))
  have h1 : ∀ σ, ∃ u : Oˣ, N e q₀ (eqToHom (of_petalSize δ e).symm)
      (b (f e σ ⟨0, by omega⟩)) = (u : O) • π (x e σ) := fun σ => ⟨u₀ * u₁, by
    rw [hbt]
    refine (h₀ _ e q₀ _ ⟨hq₀, hdet _ (by omega)⟩).trans ?_
    rw [repr_eqToHom_comp (petalSize_single e), hu₁, hu₀, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
    rfl⟩
  have h2 : ∀ j k, (∀ σ j', f e σ j' ≠ k) → N' j (b k) = 0 := fun j k hk => by
    obtain ⟨c, σ, j', rfl⟩ := hf k
    rw [hbt]
    refine apply_loopMap_eq_zero (ht c) (hdvd c j' j) (fun D n g => ?_) _ _
    rcases lt_trichotomy (c : ℕ) e with h | h | h
    · rw [hS _ (by omega), LinearMap.zero_apply]
    · obtain rfl : c = e := Fin.ext h
      exact (hk σ j' rfl).elim
    · rw [hY c h, map_zero]
  have h3 : ∀ j (w : W), ∃ (y : V') (s : ℂ), s ≠ 0 ∧ N' j y = s • w ∧ ∀ i ≠ j, N' i y = 0 := by
    intro j w
    obtain ⟨x, rfl⟩ := hπ w
    obtain ⟨t', ht'⟩ := hsep (e + j) (P (e + j))
    obtain ⟨h4, h5⟩ := hPR (e + j) (by omega) (by omega)
    refine ⟨t' x, _, mul_ne_zero hQ0 h4, ?_, fun i hi => ?_⟩
    · rw [ht' _ _ _ ⟨hQ _ (by omega), hdet _ (by omega)⟩, hS', smul_smul]
    · rw [ht' _ _ _ ⟨hQ _ (by omega), hdet _ (by omega)⟩, h5 (e + i) (by omega) (by omega)
        fun h => hi (Fin.ext (by omega)), map_zero, LinearMap.zero_apply, smul_zero]
  refine span_range_eq_of_maps hb htop (f e) (⟨0, by omega⟩ : Fin (m - e)) _ (hL q₀ hq₀O)
    h1 N' (Matrix.of B) (fun j σ j' => hbt e σ j' ▸ hB j j' _) h2 h3 hG fun w hw => ?_
  obtain ⟨y, hyL, hy⟩ := hy w hw
  obtain ⟨x, rfl⟩ := hπ w
  exact ⟨y, hyL, 1, fun j => by
    have h := hdvd e ⟨0, by omega⟩ j 0 le_rfl
    exact (hy _ _ _ h).trans ((h₀ x _ _ _ h).symm.trans ((hB j ⟨0, by omega⟩ x).trans
      (congrArg (B j _ • ·) (one_smul O _).symm)))⟩

end FurtherTheorems.GraphLikeBasis

end
