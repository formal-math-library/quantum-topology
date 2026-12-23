/-
Related families of circles with one more small translate.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.Quadruples
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Commutation
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# One more translate

Let related families of circles and a further family be given with closed sets of generators that
have guards.  A small translate of one of the related families is related to them, the generators of
the further family with it that triangles through the top join to the given ones are a closed set,
and this set has guards as well.

## Main definitions

* `FurtherProofs.FloerNaturality.addSet`: sets of generators with one for the translate.

## Main results

* `FurtherProofs.FloerNaturality.IsHalfSetting.face`: some of the families.
* `FurtherProofs.FloerNaturality.IsSide.addTranslate`: a translate of one of two related families.
* `FurtherProofs.FloerNaturality.IsHalfSetting.addTranslate`: the same against a further family.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N n : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T : Set (Fin N)}
  {a b i j l : Fin N}

/-- Every generator has a class of discs from it to itself. -/
theorem nonempty_discClass_self (x : D.Generator a b) : Nonempty (D.DiscClass x x) :=
  ⟨Quot.mk _ ⟨ContinuousMap.const _ x.1, by
    constructor <;> simp [x.2.1, x.2.2]⟩⟩

/-- **Families with a guard** at a torsion generator of two of them have no non-negative periodic
domains. -/
theorem eq_zero_of_hasBlockGuard (hk : D.k = 1) (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T)
    {S : Set (D.Generator a b)} (hS : HasBlockGuard D T ∅ S) {x : D.Generator a b} (hx : x ∈ S)
    (hx' : x ∈ torsionGenerators D m a b) : ∀ P ∈ blockDomains D T,
      (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ P p) → ∀ p ∉ ⋃ a, familySet D.curve a, P p = 0 := by
  intro P hP hpos
  obtain ⟨φ⟩ := nonempty_discClass_self x
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve b) (D.pair a b hab).crosses φ
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hn : μ = 2 * g (D.w m) := hx' φ _ _ hμ ((hg _ (FloerTheory.mem_offCurves_of_notMem
    (fun k => D.w_notMem_circle' m a k) fun k => D.w_notMem_circle' m b k) _).2 rfl)
  have key := hS x hx φ (g (D.w m)) g _
    (sub_mem hP (sub_const_mem_blockDomains hk m hab ha hb hg)) (hn ▸ hμ) hg
    (fun _ h => absurd h (notMem_empty _)) fun p hp => by
      have := hpos p hp
      simp only [Pi.sub_apply]
      omega
  intro p hp
  have := key p hp
  simp only [Pi.sub_apply] at this
  omega

/-- Related families with a guard at a torsion generator of two of them are a side. -/
theorem isSide_of_hasBlockGuard (hk : D.k = 1)
    (hT : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)) (hab : a ≠ b)
    (ha : a ∈ T) (hb : b ∈ T) {S : Set (D.Generator a b)} (hS : HasBlockGuard D T ∅ S)
    {x : D.Generator a b} (hx : x ∈ S) (hx' : x ∈ torsionGenerators D m a b) : IsSide D m T :=
  ⟨hT, eq_zero_of_hasBlockGuard hk hab ha hb hS hx hx'⟩

section Face

variable {e : Fin n → Fin N} (he : Injective e) (hn : 2 ≤ n) {T₁ : Set (Fin n)}
  (hT : ∀ a ∈ T₁, e a ∈ T)
include hT

/-- Some of related families. -/
theorem IsSide.face (h : IsSide D m T) : IsSide (D.face e he hn) m T₁ where
  joined a ha b hb := h.joined _ (hT a ha) _ (hT b hb)
  eq_zero P hP hpos p hp := by
    have hsub : ⋃ a, familySet (D.face e he hn).curve a ⊆ ⋃ a, familySet D.curve a :=
      iUnion_subset fun a => subset_iUnion (familySet D.curve) (e a)
    obtain ⟨q, hq, hqP⟩ := ((mem_closure_iff_frequently.1 (D.dense_compl_curves p)).and_eventually
      (eventually_eq_of_blockDomains hP hp)).exists
    exact hqP ▸ h.eq_zero P (mem_blockDomains_of_face he hn hT hP)
      (fun r hr => hpos r fun h' => hr (hsub h')) q hq

/-- Some of related families and a further one. -/
theorem IsHalfSetting.face {a : Fin n} {S : ∀ b : Fin N, Set (D.Generator (e a) b)}
    (H : IsHalfSetting D m f (e a) T S) :
    IsHalfSetting (D.face e he hn) m f a T₁ fun b => S (e b) where
  one := H.one
  ne b hb := fun h => H.ne _ (hT b hb) (congrArg e h)
  side := H.side.face he hn hT
  closed b hb hab := H.closed _ (hT b hb) (he.ne hab)
  guard b hb := ((H.guard _ (hT b hb)).mono (image_subset_iff.2 hT) subset_rfl subset_rfl).face he
    hn
  strong hf b hb := ((H.strong hf _ (hT b hb)).mono (image_subset_iff.2 hT) subset_rfl
    subset_rfl).face he hn

end Face

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Where there is a top generator there are torsion generators. -/
theorem nonempty_torsionGenerators {Q : D.PathOn}
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    (torsionGenerators D m a b).Nonempty := by
  have hne : θ ≠ 0 := by
    rintro rfl
    obtain ⟨-, _, _, -, -, -, h, -⟩ := hθ
    exact h (zero_mem _)
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hne
  exact ⟨y.1, mem_torsionGenerators_of_isTopGenerator hθ y hy⟩

section Translate

variable {M : MultiDiagram 3} {m : Fin M.k} {G : Fin M.d → ℝ × ℝ → M.Surface} {u : ℝ × ℝ}

/-- **A translate of one of two related families** is related to both. -/
theorem IsSide.addTranslate (Δ : MultiAnalyticData M) (hk : M.k = 1) (H : IsSide M m {1, 2})
    (hM : IsMarkedTranslate M 1 G u) (h : M.IsFurtherFamily (bandCurve G u)) :
    IsSide (M.addFamily h) m {1, 2, 3} := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ h12
  obtain ⟨θ, hθ⟩ := H.exists_isTopGenerator hk h12 (by simp) (by simp) hQ
  obtain ⟨x, hx⟩ := nonempty_torsionGenerators hθ
  have hg := (H.hasBlockGuard hk h12 (by simp) (by simp) ∅).addTranslate h12 hM h (empty_subset _)
    (S' := torsionGenerators (M.addFamily h) m 1 2) fun x hx => ⟨x, hx, rfl⟩
  refine isSide_of_hasBlockGuard (D := M.addFamily h) hk ?_ (a := 1) (b := 2) (by decide) (by simp)
    (by simp) hg hx hx
  obtain ⟨hj, hu, -, Q, hw, hG, -⟩ := hM
  have hiso := Isotopy.isSmoothCircleIsotopy_mono (hG.isSmoothCircleIsotopy_bandCurve (v := 0)
    (v' := u) (by simp) hu) (singleton_subset_iff.2 (hw (mem_range_self m)))
  rw [← hj] at hiso
  have key : ∀ a ∈ ({1, 2, 3} : Set (Fin 4)),
      AreEquivalentFamilies (M.w m) (M.curve 1) ((M.addFamily h).curve a) ∧
        AreEquivalentFamilies (M.w m) ((M.addFamily h).curve a) (M.curve 1) := by
    rintro a (rfl | rfl | rfl)
    · exact ⟨.refl, .refl⟩
    · exact ⟨H.joined 1 (by simp) 2 (by simp), H.joined 2 (by simp) 1 (by simp)⟩
    · exact ⟨.single (.inl hiso), .single (.inl (MOV.isSmoothCircleIsotopy_symm hiso))⟩
  exact fun a ha b hb => (key a ha).2.trans (key b hb).1

/-- Sets of generators of the first family and each family, with one for a further family. -/
def addSet {c : Fin M.d → Circle → M.Surface} (h : M.IsFurtherFamily c)
    (S : ∀ b : Fin 3, Set (M.Generator 0 b)) (S' : Set ((M.addFamily h).Generator 0 3)) :
    ∀ b : Fin 4, Set ((M.addFamily h).Generator 0 b)
  | 0 => S 0
  | 1 => S 1
  | 2 => S 2
  | 3 => S'

/-- **A translate of one of two related families** against a further family. -/
theorem IsHalfSetting.addTranslate (Δ : MultiAnalyticData M)
    {S : ∀ b : Fin 3, Set (M.Generator 0 b)} (H : IsHalfSetting M m f 0 {1, 2} S)
    (hM : IsMarkedTranslate M 1 G u)
    (h : M.IsFurtherFamily (bandCurve G u)) (ht : IsWaveTranslate (M.addFamily h) G 0 u 0 1 3)
    {θ : (M.addFamily h).Generator 1 3} (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G 0 u))
    (hθ' : θ ∈ torsionGenerators (M.addFamily h) m 1 3) :
    ∃ S', MatchesAlong θ (addSet h S S' 1) (addSet h S S' 3) ∧
      IsHalfSetting (M.addFamily h) m f 0 {1, 2, 3} (addSet h S S') := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  obtain ⟨S', hS', hSS⟩ := ht.exists_matchesAlong h01 h13 h03 hθ (S := S 1)
    (H.closed 1 (by simp) (by decide))
  have hside := H.side.addTranslate Δ H.one hM h
  have hg : ∀ {W : Set M.Surface}, W ⊆ range M.w → (∀ b ∈ ({1, 2} : Set (Fin 3)),
      HasBlockGuard M {1, 2} W (S b)) → ∀ b ∈ ({1, 2, 3} : Set (Fin 4)),
        HasBlockGuard (M.addFamily h) {1, 2, 3} W (addSet h S S' b) := by
    intro W hW hS
    have h₁ : HasBlockGuard (i := 0) (j := 1) (M.addFamily h) {1, 2, 3} W (S 1) :=
      (hS 1 (by simp)).addTranslate (by decide) hM h hW fun x hx => ⟨x, hx, rfl⟩
    rintro b (rfl | rfl | rfl)
    · exact h₁
    · exact (hS 2 (by simp)).addTranslate (by decide) hM h hW fun x hx => ⟨x, hx, rfl⟩
    · refine HasBlockGuard.of_triangles (D := M.addFamily h) H.one m h01 h13 h03 hside.isBlock
        (by simp) (by simp) h₁
        (fun p hp => HasBlockGuard.notMem_of_mem_w (D := M.addFamily h) p (hW hp)) fun v hv => ?_
      obtain ⟨Q, -, -, hG, hoff, -⟩ := ht.marks
      obtain ⟨ε, -, e, he⟩ := ht.copies
      obtain ⟨x, rfl⟩ := e.surjective v
      have hx := ht.nonempty_triangleClass h01 h13 h03 hG hoff (IsWaveTranslate.regions he) hθ x
      exact ⟨x, (hSS _ _ hx).2 hv, θ, hθ', hx⟩
  refine ⟨S', hSS, H.one, ?_, hside, ?_, hg subset_rfl H.guard,
    fun hf => hg (empty_subset _) (H.strong hf)⟩
  · rintro b (rfl | rfl | rfl) <;> decide
  · rintro b (rfl | rfl | rfl) _
    exacts [H.closed 1 (by simp) (by decide), H.closed 2 (by simp) (by decide), hS']

end Translate

end FurtherProofs.FloerNaturality
