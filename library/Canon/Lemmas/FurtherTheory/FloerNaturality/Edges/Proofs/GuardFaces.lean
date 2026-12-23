/-
Lemmas only: guards of faces and with further families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.WaveBlock
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.WideTranslate

/-!
# Guards of faces

A guard of a block of families depends on these families and those of its generators alone: it is
one of every face that contains them, and of the multi-diagram with a further family.  A small
translate of a family of the block joins the block.

## Main definitions

* `FurtherTheory.FloerNaturality.IsMarkedTranslate`: waves about a family, with points off their
  bands in all regions.

## Main results

* `FurtherTheory.FloerNaturality.exists_isMarkedTranslate`: they exist, with their data.
* `FurtherTheory.FloerNaturality.HasBlockGuard.face`: faces.
* `FurtherTheory.FloerNaturality.HasBlockGuard.addFamily`: further families.
* `FurtherTheory.FloerNaturality.HasBlockGuard.addTranslate`: translates join the block.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FloerTheory (mem_offCurves_of_notMem)
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N n : ℕ} {D : MultiDiagram N} {T : Set (Fin N)} {W : Set D.Surface}

/-- Domains of a block are locally constant off the circles. -/
theorem eventually_eq_of_blockDomains {P : D.Surface → ℤ} (hP : P ∈ blockDomains D T)
    {p : D.Surface} (hp : p ∉ ⋃ a, familySet D.curve a) : ∀ᶠ q in 𝓝 p, P q = P p := by
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨a, -, b, -, -, hP⟩ := hP
    refine DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve a))
      (DomainBoundary.isClosed_curves (D.isCurveFamily_curve b)) (fun z hz w hw => ?_)
      fun h => hp (h.elim (fun h => mem_iUnion.2 ⟨a, h⟩) fun h => mem_iUnion.2 ⟨b, h⟩)
    have := hP.1 z
    rw [← compl_eq_univ_sdiff] at this
    exact this hz w hw
  | zero => exact Eventually.of_forall fun _ => rfl
  | add P P' _ _ h h' =>
    filter_upwards [h, h'] with q h h'
    simp only [Pi.add_apply, h, h']
  | neg P _ h =>
    filter_upwards [h] with q h
    simp only [Pi.neg_apply, h]

/-- A property of the values of a loop and of a domain of a block holds off the circles when it
holds on a dense set. -/
theorem forall_of_dense {i j : Fin N} {x y : D.Generator i j} {φ : D.DiscClass x y}
    {g P : D.Surface → ℤ} (hg : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g)
    (hP : P ∈ blockDomains D T) {C : Set D.Surface} (hC : Dense Cᶜ) {R : ℤ → Prop}
    (h : ∀ p ∉ C, R (g p + P p)) : ∀ p ∉ ⋃ a, familySet D.curve a, R (g p + P p) := by
  intro p hp
  have hg' := hg.eventually_eq (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (mem_offCurves_of_notMem (HasBlockGuard.notMem_range hp i) (HasBlockGuard.notMem_range hp j))
  obtain ⟨q, hq, hqg, hqP⟩ := ((mem_closure_iff_frequently.1 (hC p)).and_eventually
    (hg'.and (eventually_eq_of_blockDomains hP hp))).exists
  rw [← hqg, ← hqP]
  exact h q hq

/-- The wave `u` in the bands `G` about the `j`-th family of a multi-diagram, when points off the
bands see all regions. -/
structure IsMarkedTranslate (M : MultiDiagram N) (j : Fin N) (G : Fin M.d → ℝ × ℝ → M.Surface)
    (u : ℝ × ℝ) : Prop where
  /-- The family is the core of the bands. -/
  curve_eq : M.curve j = bandCurve G 0
  /-- The wave stays in the bands. -/
  lt_one : |u.1| + |u.2| < 1
  /-- It is not the core. -/
  ne_zero : u ≠ 0
  /-- Points off the bands, the basepoints among them, see all regions. -/
  marks : ∃ Q, range M.w ⊆ Q ∧ IsBandFamily Q G ∧ ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c),
    ∃ z ∈ Q, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (M.curve i c))ᶜ p

/-- **Wide translates**, with data for which the structures of given data are nearly symmetric. -/
theorem exists_isMarkedTranslate (M : MultiDiagram N) (j : Fin N) (Δ : MultiAnalyticData M) :
    ∃ (G : Fin M.d → ℝ × ℝ → M.Surface) (u : ℝ × ℝ) (h : M.IsFurtherFamily (bandCurve G u))
      (Δ' : MultiAnalyticData (M.addFamily h)), IsMarkedTranslate M j G u ∧
      (∀ i ≠ j, IsWaveTranslate (M.addFamily h) G 0 u i.castSucc j.castSucc (Fin.last N)) ∧
      Δ'.metric = Δ.metric ∧ Δ'.nearDiagonal ⊆ Δ.nearDiagonal := by
  obtain ⟨G, u, h, Δ', Q, hw, hG, hQ, hj, hT, hΔ⟩ := exists_wideTranslate_marked M j Δ
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 M.two_le
  obtain ⟨i, hi⟩ := exists_ne j
  exact ⟨G, u, h, Δ', ⟨hj, (hT i hi).lt_one', (hT i hi).ne.symm, Q, hw, hG, hQ⟩, hT, hΔ⟩

namespace HasBlockGuard

/-- **Faces.**  A guard is one of every face that contains the families. -/
theorem face {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n) {T : Set (Fin n)} {i j : Fin n}
    {S : Set (D.Generator (e i) (e j))} (hS : HasBlockGuard D (e '' T) W S) :
    HasBlockGuard (i := i) (j := j) (D.face e he hn) T W S := by
  intro x hx φ m g P hP hμ hg hgW hle
  have hsub : ⋃ a, familySet (D.face e he hn).curve a ⊆ ⋃ a, familySet D.curve a :=
    iUnion_subset fun a => subset_iUnion (familySet D.curve) (e a)
  have hPD : P ∈ blockDomains D (e '' T) := AddSubgroup.closure_mono (by
    rintro P ⟨a, ha, b, hb, hab, hP⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, he.ne hab, hP⟩) hP
  exact forall_of_dense hg hP (R := (· = m)) D.dense_compl_curves
    (hS x hx φ m g P hPD hμ hg hgW fun p hp => hle p fun h => hp (hsub h))

variable {M : MultiDiagram N} {c : Fin M.d → Circle → M.Surface} (h : M.IsFurtherFamily c)
  {i j l : Fin N} {W : Set M.Surface}

/-- **Further families.**  A guard is one of the multi-diagram with a further family. -/
theorem addFamily {S : Set (M.Generator i j)} (hS : HasBlockGuard M T W S)
    {S' : Set ((M.addFamily h).Generator i.castSucc j.castSucc)}
    (hSS : ∀ x ∈ S', ∃ y ∈ S, y.1 = x.1) :
    HasBlockGuard (M.addFamily h) (Fin.castSucc '' T) W S' := by
  intro x hx φ m g P hP hμ hg hgW hle
  obtain ⟨⟨_, hxM⟩, hy, rfl⟩ := hSS x hx
  have hcurve : ∀ a : Fin N, (M.addFamily h).curve a.castSucc = M.curve a := fun a => by simp
  have key : ∀ a b : Fin M.d → Circle → M.Surface, a = M.curve i → b = M.curve j →
      ∀ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x.1,
        IsMaslovIndex (range ∘ a) (range ∘ b) φ (2 * m) → IsDomain (range ∘ a) (range ∘ b) φ g →
          ∃ φ' : M.DiscClass ⟨x.1, hxM⟩ ⟨x.1, hxM⟩,
            IsMaslovIndex (range ∘ M.curve i) (range ∘ M.curve j) φ' (2 * m) ∧
              IsDomain (range ∘ M.curve i) (range ∘ M.curve j) φ' g := by
    rintro _ _ rfl rfl φ h₁ h₂
    exact ⟨φ, h₁, h₂⟩
  obtain ⟨φ', hμ', hg'⟩ := key _ _ (hcurve i) (hcurve j) φ hμ hg
  have hPM : P ∈ blockDomains M T := AddSubgroup.closure_mono (by
    rintro P ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hP⟩
    rw [hcurve, hcurve] at hP
    exact ⟨a, ha, b, hb, fun e => hab (e ▸ rfl), hP⟩) hP
  have hsub : ⋃ a, familySet M.curve a ⊆ ⋃ a, familySet (M.addFamily h).curve a :=
    iUnion_subset fun a => by
      have : familySet M.curve a = familySet (M.addFamily h).curve a.castSucc := by
        simp [familySet]
      exact this ▸ subset_iUnion (familySet (M.addFamily h).curve) a.castSucc
  have := hS _ hy φ' m g P hPM hμ' hg' hgW (forall_of_dense hg' hPM (R := (m ≤ ·))
    (M.addFamily h).dense_compl_curves hle)
  exact fun p hp => this p fun hp' => hp (hsub hp')

/-- **Translates join the block.** -/
theorem addTranslate (hjl : j ≠ l) {i i' : Fin N} {S : Set (M.Generator i i')}
    (hS : HasBlockGuard M {j, l} W S) {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ}
    (hM : IsMarkedTranslate M j G u) (h : M.IsFurtherFamily (bandCurve G u)) (hW : W ⊆ range M.w)
    {S' : Set ((M.addFamily h).Generator i.castSucc i'.castSucc)}
    (hSS : ∀ x ∈ S', ∃ y ∈ S, y.1 = x.1) :
    HasBlockGuard (M.addFamily h) {j.castSucc, l.castSucc, Fin.last N} W S' := by
  obtain ⟨hj, hu, hu0, Q, hwQ, hG, hQ⟩ := hM
  have hset : ⋃ a ∈ {a | a ≠ Fin.last N}, familySet (M.addFamily h).curve a =
      ⋃ i, ⋃ c, range (M.curve i c) := by
    refine subset_antisymm (iUnion₂_subset fun a ha => ?_) (iUnion_subset fun a => ?_)
    · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
      simpa [familySet] using subset_iUnion (fun i => ⋃ c, range (M.curve i c)) a
    · have : ⋃ c, range (M.curve a c) = familySet (M.addFamily h).curve a.castSucc := by
        simp [familySet]
      exact this ▸ subset_iUnion₂_of_subset a.castSucc (Fin.castSucc_ne_last a) subset_rfl
  have hS₁ := hS.addFamily h hSS
  rw [image_pair] at hS₁
  exact HasBlockGuard.of_waves (D := M.addFamily h) hG (v := 0) (v' := u) (by simp)
    (by simpa using hu) hu0.symm
    (by simpa using hj) (by simp) (fun e => hjl (Fin.castSucc_injective N e))
    (Fin.castSucc_ne_last l) (Fin.castSucc_ne_last j) hwQ (Fin.castSucc_ne_last i)
    (Fin.castSucc_ne_last i') hS₁ (hW.trans hwQ)
    (fun x hx => notMem_of_mem_w (D := M.addFamily h) x (hW hx)) (hset ▸ hQ)

end HasBlockGuard

end FurtherTheory.FloerNaturality

end
