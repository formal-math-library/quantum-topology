import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.MatchingClosed

/-!
# Matching on a surgery triple

Let the loops of the first pair of a triple have constant domains, as on a rational homology
sphere, and let the generators of the second pair be joined.  Two multiplicative signs of these
pairs are then read from the domains off all curves by one sign of functions there, up to a sign
at each generator, and that sign gives those of the third pair and of the triangles.  So any two
systems of the first two pairs carry a system for triangles with some system of the third, however
the corners of triangles are joined.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.exists_triangle_characters_of_rigid`: the signs.
* `FurtherProofs.DInvariant.FarFloer.Signs.exists_system_forall_of_rigid`: the system of the third
  pair.
-/

open scoped Manifold ContDiff Topology

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation FarFloer.ContactIndependence

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

section Characters

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  {χab : ∀ ⦃x y : ↥(torus a ∩ torus b)⦄,
    WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → ℤˣ}
  {χbc : ∀ ⦃x y : ↥(torus b ∩ torus c)⦄,
    WhitneyClass (torus b) (torus c) (x : SymmetricProductSpace S d) y → ℤˣ}

/-- **The signs of a rigid and a joined pair.**  If the loops of the first pair have constant
domains and sign one, the generators of the second are joined and its loops with one parity off
all curves have sign one, then splicing at the three vertices is multiplication for some signs of
the third pair and of the triangles. -/
theorem exists_triangle_characters_of_rigid
    (hab : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χab (x := x) (y := z) (juxtapose φ φ') = χab φ * χab φ')
    (hbc : ∀ ⦃x y z : ↥(torus b ∩ torus c)⦄
      (φ : WhitneyClass (torus b) (torus c) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) z),
      χbc (x := x) (y := z) (juxtapose φ φ') = χbc φ * χbc φ')
    (hrig : ∀ (x : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x) (F : S → ℤ),
      IsDomain a b φ F →
        χab (x := x) (y := x) φ = 1 ∧ ∃ k, ∀ p ∈ offCurves a b, F p = k)
    (hpar : ∀ (y : ↥(torus b ∩ torus c))
      (φ : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y) (F : S → ℤ) (k : ℤ),
      IsDomain b c φ F → (∀ p ∈ offTriple a b c, (2 : ℤ) ∣ F p - k) →
        χbc (x := y) (y := y) φ = 1)
    (hjoined : ∀ y y' : ↥(torus b ∩ torus c),
      Nonempty (WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y')) :
    ∃ (χac : ∀ ⦃v v' : ↥(torus a ∩ torus c)⦄,
        WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v' → ℤˣ)
      (ε : ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄,
        TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v → ℤˣ),
      (∀ ⦃u v w : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus a) (torus c) (u : SymmetricProductSpace S d) v)
        (φ' : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) w),
        χac (v := u) (v' := w) (juxtapose φ φ') = χac φ * χac φ') ∧
      (∀ ⦃v v' : ↥(torus a ∩ torus c)⦄
        (φ φ' : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v')
        (F F' : S → ℤ) (k : ℤ), IsDomain a c φ F → IsDomain a c φ' F' →
        (∀ p ∈ offCurves a c, F' p = F p + k) → χac φ' = χac φ) ∧
      (∀ ⦃x' x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus a) (torus b) (x' : SymmetricProductSpace S d) x)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x') (y := y) (v := v) (spliceFirst φ ψ) = χab φ * ε ψ) ∧
      (∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y' y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus b) (torus c) (y' : SymmetricProductSpace S d) y)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x) (y := y') (v := v) (spliceSecond φ ψ) = χbc φ * ε ψ) ∧
      ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v v' : ↥(torus a ∩ torus c)⦄
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
        (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v'),
        ε (x := x) (y := y) (v := v') (spliceThird ψ φ) = ε ψ * χac φ := by
  classical
  obtain ⟨hsab, hsbc, hsac⟩ := offTriple_subset (a := a) (b := b) (c := c)
  have hfree : ∀ p : ↥(offTriple a b c), (∀ i, (p : S) ∉ a i) ∧ (∀ i, (p : S) ∉ b i) ∧
      ∀ i, (p : S) ∉ c i := fun p =>
    ⟨(notMem_of_mem_offCurves (hsab p.2)).1, (notMem_of_mem_offCurves (hsab p.2)).2,
      (notMem_of_mem_offCurves (hsbc p.2)).2⟩
  -- one sign of functions off all curves reads the second pair
  obtain ⟨G, l, hG, hG1, hl⟩ : ∃ (G : (↥(offTriple a b c) → ℤ) → ℤˣ)
      (l : ↥(torus b ∩ torus c) → ℤˣ),
      (∀ f h, G (f + h) = G f * G h) ∧ (∀ n : ℤ, G (fun _ => n) = 1) ∧
      ∀ (y y' : ↥(torus b ∩ torus c))
        (φ : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y') (F : S → ℤ),
        IsDomain b c φ F → χbc φ = l y * l y' * G (fun p => F p) := by
    rcases isEmpty_or_nonempty ↥(torus b ∩ torus c) with hy | ⟨⟨y₀⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl,
        fun y => isEmptyElim y⟩
    obtain ⟨A, gA, hgA, hA, hA'⟩ := exists_loop_sign hbc (U := offTriple a b c) y₀
      fun φ F hF h0 => hpar y₀ φ F 0 hF fun p hp => by simp [h0 p hp]
    obtain ⟨G, hG, hG1, hGA, -⟩ := exists_common_extension A ⊥ gA (fun _ => 1) hgA
      (fun _ _ => (one_mul 1).symm) fun f h n hn => by
      obtain ⟨φ, F, hF, hFe, hφ⟩ := hA f
      refine hφ.symm.trans (hpar y₀ φ F n hF fun p hp => ?_)
      have := hn ⟨p, hp⟩
      rwa [← hFe, AddSubgroup.mem_bot.1 h.2, Pi.zero_apply, sub_zero] at this
    obtain ⟨l, hl⟩ := hA' G hG hGA
    exact ⟨G, l, hG, hG1, fun y y' φ F hF => hl y y' φ F (hjoined y₀ y) hF⟩
  -- and the first pair, one class of joined generators at a time
  have hk₀ : ∀ x₀ : ↥(torus a ∩ torus b), ∃ k : ↥(torus a ∩ torus b) → ℤˣ,
      ∀ (x x' : ↥(torus a ∩ torus b))
        (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') (F : S → ℤ),
        Nonempty (WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x) →
        IsDomain a b φ F → χab φ = k x * k x' * G (fun p : ↥(offTriple a b c) => F p) := by
    intro x₀
    obtain ⟨A, gA, -, hA, hA'⟩ := exists_loop_sign hab (U := offTriple a b c) x₀
      fun φ F hF _ => (hrig x₀ φ F hF).1
    refine hA' G hG fun f => ?_
    obtain ⟨φ, F, hF, hFe, hφ⟩ := hA f
    obtain ⟨h1, n, hn⟩ := hrig x₀ φ F hF
    rw [← hφ, h1, ← hFe, show (fun p : ↥(offTriple a b c) => F p) = fun _ => n from
      funext fun p => hn _ (hsab p.2)]
    exact hG1 n
  choose k₀ hk₀ using hk₀
  let r : ↥(torus a ∩ torus b) → ↥(torus a ∩ torus b) := fun x =>
    (Quotient.mk (joinedSetoid a b) x).out
  let k : ↥(torus a ∩ torus b) → ℤˣ := fun x => k₀ (r x) x
  have hk : ∀ (x x' : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') (F : S → ℤ),
      IsDomain a b φ F → χab φ = k x * k x' * G (fun p : ↥(offTriple a b c) => F p) :=
    fun x x' φ F hF => by
    have hr : r x' = r x :=
      congrArg Quotient.out (Quotient.sound (s := joinedSetoid a b) ⟨φ⟩).symm
    show _ = k₀ (r x) x * k₀ (r x') x' * _
    rw [hr]
    exact hk₀ (r x) x x' φ F
      (Quotient.exact (Quotient.out_eq (Quotient.mk (joinedSetoid a b) x))) hF
  choose dac hdac using fun (v v' : ↥(torus a ∩ torus c))
    (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v') => exists_isDomain φ
  choose dtri hdtri using fun (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple a b c)) =>
      exists_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ
  have huniq : ∀ {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
      {v : ↥(torus a ∩ torus c)}
      (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
      (p : ↥(offTriple a b c)) {n : ℤ}, IsTriangleMultiplicity (p : S) ψ n →
        dtri x y v ψ p = n := fun ψ p n hn =>
    (existsUnique_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ).unique
      (hdtri _ _ _ ψ p) hn
  refine ⟨fun v v' φ => G (fun p => dac v v' φ p),
    fun x y v ψ => k x * l y * G (dtri x y v ψ),
    fun u v w φ φ' => ?_, fun v v' φ φ' F F' n hF hF' he => ?_, fun x' x y v φ ψ => ?_,
    fun x y' y v φ ψ => ?_, fun x y v v' ψ φ => ?_⟩
  · show G _ = G _ * G _
    rw [← hG]
    exact congrArg _ (funext fun p => (hdac u w _).eqOn
      (isDomain_juxtapose u.2 v.2 w.2 (hdac u v φ) (hdac v w φ')) (hsac p.2))
  · show G _ = G _
    rw [show (fun p : ↥(offTriple a b c) => dac v v' φ' p) =
      (fun p : ↥(offTriple a b c) => dac v v' φ p) + fun _ => n from funext fun p => by
        rw [Pi.add_apply, (hdac v v' φ').eqOn hF' (hsac p.2), he _ (hsac p.2),
          (hdac v v' φ).eqOn hF (hsac p.2)], hG, hG1, mul_one]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k x' * l y * G _ = χab φ * (k x * l y * G _)
    rw [hk x' x φ F hF,
      show dtri x' y v (spliceFirst φ ψ) = (fun p : ↥(offTriple a b c) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceFirst (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsab p.2) _).2 rfl) (hdtri x y v ψ p)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (k x) (k x), Int.units_mul_self, one_mul]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k x * l y' * G _ = χbc φ * (k x * l y * G _)
    rw [hl y' y φ F hF,
      show dtri x y' v (spliceSecond φ ψ) = (fun p : ↥(offTriple a b c) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceSecond (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsbc p.2) _).2 rfl) (hdtri x y v ψ p)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (l y) (l y), Int.units_mul_self, one_mul]
  · show k x * l y * G _ = k x * l y * G _ * G _
    rw [show dtri x y v' (spliceThird ψ φ) =
        dtri x y v ψ + fun p : ↥(offTriple a b c) => dac v v' φ p from
      funext fun p => huniq _ p (isTriangleMultiplicity_spliceThird (hfree p).1 (hfree p).2.1
        (hfree p).2.2 (hdtri x y v ψ p) ((hdac v v' φ _ (hsac p.2) _).2 rfl)), hG, ← mul_assoc]

end Characters

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [NeZero d] [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o₀ab oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {o₀bc obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}

/-- **Matching on a surgery triple, for all paths.**  If the loops of the first pair have constant
domains and the generators of the second pair are joined, any two systems of these pairs have a
system of the third pair with which they carry a system for triangles wherever some systems do. -/
theorem exists_system_forall_of_rigid (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hconst : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x) (F : S → ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F →
        ∃ k, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), F p = k)
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    (h𝒥ab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (hjoinab : ∀ J₀ ∈ 𝒥ab, ∀ J₁ ∈ 𝒥ab,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ab) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji Ji' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJi : Ji ∈ 𝒥ab) (hJi' : Ji' ∈ 𝒥bc)
    (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji s q v = (Complex.I • v : Fin d → ℂ))
    (hi' : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji' s q v = (Complex.I • v : Fin d → ℂ))
    (o₀ac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))) :
    ∃ oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)),
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χab, hrab, hmab, hcab⟩ :=
    exists_ratio_character ha hb hab has hbs h𝒥ab hjoinab hJi hi o₀ab oab
  obtain ⟨χbc, hrbc, hmbc, hcbc⟩ :=
    exists_ratio_character hb hc hbc hbs hcs h𝒥bc hjoinbc hJi' hi' o₀bc obc
  obtain ⟨χac, ε, hmac, hdom, h₁, h₂, h₃⟩ :=
    exists_triangle_characters_of_rigid (χab := χab) (χbc := χbc) hmab hmbc
    (fun x φ F hF => by
      obtain ⟨n, hn⟩ := hconst x φ F hF
      exact ⟨hcab x φ F n hF hn, n, hn⟩)
    (fun y φ F n hF h => eq_one_of_parity hb hc hbc hmbc hcbc y φ F n hF fun p hp => by
      obtain ⟨q, hq, hqa⟩ := mem_closure_iff_nhds.1
        (dense_compl_iUnion_range ha p) _
        (inter_mem ((isOpen_offCurves hb.isClosed_range hc.isClosed_range).mem_nhds hp)
          (hF.eventually_eq hb hc hp))
      have := h q ⟨fun hm => hm.elim hqa fun hm => hq.1 (Or.inl hm), hq.1⟩
      rwa [show F q = F p from hq.2] at this)
    hjoined
  obtain ⟨oac, hrac⟩ := exists_orientation_of_character ha hc hac o₀ac hmac hdom
  exact ⟨oac, fun _ _ _ _ _ o => ⟨twistTriangle o ε hrab hrbc hrac h₁ h₂ h₃⟩⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
