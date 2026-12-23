/-
The untwisted complex of two families of circles as a quotient of the twisted one.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Lattice
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Laurent
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.TwistedDifferential
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Untwisting

/-!
# The untwisted complex as a quotient

When the homology of the totally twisted complex `CF^∞` is the group of Laurent polynomials, the
untwisted complex, for signs in a ratio to those of the twisted one, is its quotient by the lattice
of periodic domains.

## Main definitions and results

* `HeegaardFloer.TwistedTriple α β z G x₀`: the basis of the twisted complex.
* `HeegaardFloer.TwistedTriple.differential`: its differential.
* `HeegaardFloer.exists_untwisting_of_hasLaurentHomology`: the quotient.
-/

open Set FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}

/-- The normalised domain of a class. -/
theorem hasNormalizedDomain_iff (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    (φ : Cls α β x y) (n : ℤ) (P : S → ℤ) :
    AnalyticDiagram.HasNormalizedDomain SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ n P ↔
      n = classMultiplicity φ z ∧ P = (classShift z φ).2 := by
  have hd := isDomain_classMultiplicity φ
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain rfl := (hd z hz n).1 h1
    refine ⟨rfl, funext fun p => ?_⟩
    simp only [classShift]
    split_ifs with hp
    · have := (hd p hp _).1 (h2 p hp)
      omega
    · exact h3 p (not_not.1 hp)
  · rintro ⟨rfl, rfl⟩
    refine ⟨(hd z hz _).2 rfl, fun p hp => (hd p hp _).2 ?_, fun p hp => ?_⟩
    · have hp' : p ∈ offCurves (range ∘ α) (range ∘ β) := hp
      simp [classShift, hp']
    · have hp' : p ∉ offCurves (range ∘ α) (range ∘ β) := not_not.2 hp
      simp [classShift, hp']

/-- The basis of the twisted complex. -/
theorem mem_twistedBasis_iff (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) {G : Set (Gen α β)}
    {x₀ : Gen α β} {t : Gen α β × ℤ × (S → ℤ)} :
    t ∈ AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z G x₀ ↔
      t.1 ∈ G ∧ ∃ ψ : Cls α β x₀ t.1, (classShift z ψ).2 = t.2.2 :=
  and_congr_right fun _ => ⟨fun ⟨ψ, n, h⟩ => ⟨ψ, ((hasNormalizedDomain_iff hz ψ n _).1 h).2.symm⟩,
    fun ⟨ψ, h⟩ => ⟨ψ, _, (hasNormalizedDomain_iff hz ψ _ _).2 ⟨rfl, h.symm⟩⟩⟩

variable (α β z) in
/-- The triples of the twisted complex at `x₀`, with the normalised domains of the classes from
`x₀`. -/
abbrev TwistedTriple (G : Set (Gen α β)) (x₀ : Gen α β) : Type :=
  {t : Gen α β × ℤ × (S → ℤ) // t.1 ∈ G ∧ ∃ ψ : Cls α β x₀ t.1, (classShift z ψ).2 = t.2.2}

namespace TwistedTriple

variable {G : Set (Gen α β)} {x₀ : Gen α β} (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
  {A : Type*} [AddCommGroup A] {L : A →+ ℤ × (S → ℤ)}
  (hL : ∀ a, ∃ ψ : Cls α β x₀ x₀, (classShift z ψ).2 = (L a).2)

/-- The triple with another level, its domain changed by that of a loop. -/
def shift (a : A) (v : TwistedTriple α β z G x₀) : TwistedTriple α β z G x₀ :=
  ⟨(v.1.1, v.1.2 + L a), v.2.1, by
    obtain ⟨ψ, hψ⟩ := hL a
    obtain ⟨φ, hφ⟩ := v.2.2
    exact ⟨juxtapose ψ φ, by
      rw [classShift_juxtapose hz, Prod.snd_add, hψ, hφ, Prod.snd_add, add_comm]⟩⟩

theorem shift_zero : shift (G := G) hz hL 0 = id :=
  funext fun v => Subtype.ext (Prod.ext rfl
    ((congrArg (v.1.2 + ·) (map_zero L)).trans (add_zero _)))

theorem shift_add (a a' : A) : shift (G := G) hz hL (a + a') = shift hz hL a ∘ shift hz hL a' :=
  funext fun v => Subtype.ext (Prod.ext rfl ((congrArg (v.1.2 + ·) (map_add L a a')).trans
    ((congrArg (v.1.2 + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm)))

/-- The triple at the end of a class. -/
def move (v : TwistedTriple α β z G x₀) (y : G) (φ : Cls α β v.1.1 y.1) :
    TwistedTriple α β z G x₀ :=
  ⟨(y.1, v.1.2 + classShift z φ), y.2, by
    obtain ⟨ψ, hψ⟩ := v.2.2
    exact ⟨juxtapose ψ φ, by rw [classShift_juxtapose hz, Prod.snd_add, hψ, Prod.snd_add]⟩⟩

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (w : ∀ x y : Gen α β, Cls α β x y →
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ)

variable (J G x₀) in
/-- The differential on these triples. -/
def differential : Module.End ℤ (TwistedTriple α β z G x₀ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun v => ∑ᶠ τ : Σ y : G, Disc α β J v.1.1 y.1,
    Finsupp.single (v.move hz τ.1 τ.2.1.1) (w v.1.1 τ.1.1 τ.2.1.1 τ.2.2.1)

theorem differential_single (v : TwistedTriple α β z G x₀) (r : ℤ) :
    differential G x₀ hz J w (Finsupp.single v r) =
      ∑ᶠ τ : Σ y : G, Disc α β J v.1.1 y.1,
        Finsupp.single (v.move hz τ.1 τ.2.1.1) (r * w v.1.1 τ.1.1 τ.2.1.1 τ.2.2.1) := by
  rw [differential, Finsupp.linearCombination_single, smul_finsum]
  exact finsum_congr fun τ => by rw [Finsupp.smul_single, smul_eq_mul]

variable [Finite (Gen α β)] (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))

include hfin in
/-- The differential commutes with shifts. -/
theorem differential_shift (a : A) (x : TwistedTriple α β z G x₀ →₀ ℤ) :
    differential G x₀ hz J w (Finsupp.mapDomain (shift hz hL a) x) =
      Finsupp.mapDomain (shift hz hL a) (differential G x₀ hz J w x) := by
  suffices h : differential G x₀ hz J w ∘ₗ Finsupp.lmapDomain ℤ ℤ (shift hz hL a) =
      Finsupp.lmapDomain ℤ ℤ (shift hz hL a) ∘ₗ differential G x₀ hz J w from
    LinearMap.congr_fun h x
  refine Finsupp.lhom_ext fun v r => ?_
  have := fun y : G => hfin v.1.1 v.2.1 y.1 y.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, differential_single, differential_single]
  have h := AddMonoidHom.map_finsum (Finsupp.lmapDomain ℤ ℤ (shift hz hL a)).toAddMonoidHom
    (f := fun τ : Σ y : G, Disc α β J v.1.1 y.1 =>
      Finsupp.single (v.move hz τ.1 τ.2.1.1) (r * w v.1.1 τ.1.1 τ.2.1.1 τ.2.2.1)) (toFinite _)
  refine Eq.trans (finsum_congr fun τ => ?_) h.symm
  refine Eq.trans ?_ (Finsupp.mapDomain_single (f := shift hz hL a)).symm
  exact congrArg (Finsupp.single · _) (Subtype.ext (Prod.ext rfl (add_right_comm _ _ _)))

include hfin in
/-- The triples form a subcomplex of the twisted complex. -/
theorem lmapDomain_differential (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hJ : ∀ (x y : Gen α β) (τ : Disc α β J x y), 0 ≤ classMultiplicity τ.1.1 z)
    (x : TwistedTriple α β z G x₀ →₀ ℤ) :
    Finsupp.lmapDomain ℤ ℤ Subtype.val (differential G x₀ hz J w x) =
      twistedDifferential α β z J w G (Finsupp.lmapDomain ℤ ℤ Subtype.val x) := by
  suffices h : Finsupp.lmapDomain ℤ ℤ Subtype.val ∘ₗ differential G x₀ hz J w =
      twistedDifferential α β z J w G ∘ₗ Finsupp.lmapDomain ℤ ℤ Subtype.val from
    LinearMap.congr_fun h x
  refine Finsupp.lhom_ext fun v r => ?_
  have := fun y : G => hfin v.1.1 v.2.1 y.1 y.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, differential_single]
  refine (AddMonoidHom.map_finsum (Finsupp.lmapDomain ℤ ℤ Subtype.val).toAddMonoidHom
    (toFinite _)).trans (Eq.trans ?_ ((congrArg (twistedDifferential α β z J w G)
      (Finsupp.mapDomain_single (f := Subtype.val) (a := v) (b := r))).trans
        (twistedDifferential_single hα hβ hαβ hz hJ w (hfin v.1.1 v.2.1) v.1.2 r)).symm)
  exact finsum_congr fun τ => Finsupp.mapDomain_single

end TwistedTriple

variable (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))

include hα hβ hαβ hz

/-- The lattice of the normalised domains of loops, with the powers of `U` by which they act. -/
theorem exists_lattice_and_power [CompactSpace S] {x₀ : Gen α β} (hx₀ : Nonempty (Cls α β x₀ x₀))
    (heven : ∀ (ψ : Cls α β x₀ x₀) (μ : ℤ), IsMaslovIndex (range ∘ α) (range ∘ β) ψ μ → Even μ) :
    ∃ (b : ℕ) (L : (Fin b → ℤ) →+ (S → ℤ)) (κ : (Fin b → ℤ) →+ ℤ), Function.Injective L ∧
      (∀ P, (∃ g, L g = P) ↔ ∃ ψ : Cls α β x₀ x₀, (classShift z ψ).2 = P) ∧
      ∀ i, ∃ (ψ : Cls α β x₀ x₀) (k : ℤ), (classShift z ψ).2 = L (Pi.single i 1) ∧
        IsMaslovIndex (range ∘ α) (range ∘ β) ψ (2 * k) ∧
          κ (Pi.single i 1) = k - classMultiplicity ψ z := by
  obtain ⟨b, L, hL, h⟩ := exists_lattice hα hβ hαβ hz x₀ hx₀
  have h1 (i : Fin b) : ∃ (ψ : Cls α β x₀ x₀) (k : ℤ), (classShift z ψ).2 = L (Pi.single i 1) ∧
      IsMaslovIndex (range ∘ α) (range ∘ β) ψ (2 * k) := by
    obtain ⟨ψ, hψ⟩ := (h _).1 ⟨Pi.single i 1, rfl⟩
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ ψ
    obtain ⟨k, rfl⟩ := (even_iff_exists_two_mul).1 (heven ψ μ hμ)
    exact ⟨ψ, k, hψ, hμ⟩
  choose ψ k hψ hk using h1
  refine ⟨b, L, (Fintype.linearCombination ℤ
    fun i => k i - classMultiplicity (ψ i) z).toAddMonoidHom, hL, h,
    fun i => ⟨ψ i, k i, hψ i, hk i, ?_⟩⟩
  exact (Fintype.linearCombination_apply_single ℤ _ i 1).trans (one_smul _ _)

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {G : Set (Gen α β)}
  {x₀ : Gen α β} {w w' : ∀ x y : Gen α β, Cls α β x y →
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ}
  {b : ℕ} {L : (Fin b → ℤ) →+ (S → ℤ)} {κ : (Fin b → ℤ) →+ ℤ}

/-- The untwisted complex is a quotient of the twisted one. -/
theorem exists_untwisting_of_hasLaurentHomology [Finite (Gen α β)] (hLinj : Function.Injective L)
    (hL : ∀ P, (∃ g, L g = P) ↔ ∃ ψ : Cls α β x₀ x₀, (classShift z ψ).2 = P)
    (hκ : ∀ i, ∃ (ψ : Cls α β x₀ x₀) (k : ℤ), (classShift z ψ).2 = L (Pi.single i 1) ∧
      IsMaslovIndex (range ∘ α) (range ∘ β) ψ (2 * k) ∧
        κ (Pi.single i 1) = k - classMultiplicity ψ z)
    (hG : ∀ x ∈ G, ∀ y, y ∈ G ↔ Nonempty (Cls α β x y)) (hx₀ : x₀ ∈ G)
    (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))
    (hJ : ∀ (x y : Gen α β) (τ : Disc α β J x y), 0 ≤ classMultiplicity τ.1.1 z)
    (hw : ∀ x ∈ G, ∀ (v : Gen α β) (g : ℤ × (S → ℤ)),
      ∑ᶠ c : {c : Composable α β J x v // classShift z (glue c) = g},
        w x c.1.1 c.1.2.1.1.1 c.1.2.1.2.1 * w c.1.1 v c.1.2.2.1.1 c.1.2.2.2.1 = 0)
    (h : HasLaurentHomology (twistedDifferential α β z J w G)
      (AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z G x₀)
      (AnalyticDiagram.IsUPowerShift.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z x₀))
    {ρ : ∀ x y : Gen α β, Cls α β x y → ℤˣ}
    (hρ : ∀ x y v (φ : Cls α β x y) (ψ : Cls α β y v),
      ρ x v (juxtapose φ ψ) = ρ x y φ * ρ y v ψ)
    (hρ' : ∀ x y (φ φ' : Cls α β x y), (classShift z φ).2 = (classShift z φ').2 →
      ρ x y φ = ρ x y φ')
    (hw' : ∀ x y φ O, w' x y φ O = ρ x y φ * w x y φ O) {c : G → G → ℤ → ℤ}
    (hc : ∀ x y n, c x y n = ∑ᶠ τ : {τ : Disc α β J x.1 y.1 // classMultiplicity τ.1.1 z = n},
      w' x.1 y.1 τ.1.1.1 τ.1.2.1) :
    ∃ (V : Type) (χ : Multiplicative (Fin b → ℤ) →* ℤˣ) (δ : Module.End ℤ (V →₀ ℤ)) (U : V → V),
      Nonempty (Untwisting χ κ δ U (levelDifferential c Flavour.infinity.levels)
        fun p => (p.1, ⟨p.2 - 1, trivial⟩)) ∧
      (χ = 1 ↔ ∀ ψ : Cls α β x₀ x₀, ρ x₀ x₀ ψ = 1) := by
  classical
  let M : ℤ × (Fin b → ℤ) →+ ℤ × (S → ℤ) := (AddMonoidHom.id ℤ).prodMap L
  have hM (a : ℤ × (Fin b → ℤ)) : ∃ ψ : Cls α β x₀ x₀, (classShift z ψ).2 = (M a).2 :=
    (hL _).1 ⟨a.2, rfl⟩
  have hset : AnalyticDiagram.twistedBasis.model SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z
      G x₀ = {t | t.1 ∈ G ∧ ∃ ψ : Cls α β x₀ t.1, (classShift z ψ).2 = t.2.2} :=
    Set.ext fun _ => mem_twistedBasis_iff hz
  rw [hset] at h
  obtain ⟨e, he, he0, he1⟩ := h.exists_value
    (δ' := TwistedTriple.differential G x₀ hz J w)
    (TwistedTriple.lmapDomain_differential hz w hfin hα hβ hαβ hJ)
  have hδ := TwistedTriple.differential_shift hz hM w hfin
  -- all shifts act by powers of `U`
  choose ψ k hψ hk hψk using hκ
  let p : ℤ × (Fin b → ℤ) →+ ℤ := κ.comp (AddMonoidHom.snd _ _) - AddMonoidHom.fst _ _
  let s : Set (ℤ × (Fin b → ℤ)) :=
    insert (-1, 0) (range fun i => (-classMultiplicity (ψ i) z, Pi.single i 1))
  have hs : AddSubgroup.closure s = ⊤ := by
    have h1 (n : ℤ) : ((n, 0) : ℤ × (Fin b → ℤ)) ∈ AddSubgroup.closure s := by
      have := zsmul_mem (AddSubgroup.subset_closure (mem_insert _ _) :
        ((-1, 0) : ℤ × (Fin b → ℤ)) ∈ AddSubgroup.closure s) (-n)
      simpa using this
    have h2 (i : Fin b) : ((0, Pi.single i 1) : ℤ × (Fin b → ℤ)) ∈ AddSubgroup.closure s := by
      have := add_mem (AddSubgroup.subset_closure (mem_insert_of_mem _ (mem_range_self i)) :
        _ ∈ AddSubgroup.closure s) (h1 (classMultiplicity (ψ i) z))
      simpa using this
    refine (AddSubgroup.eq_top_iff' _).2 fun ⟨n, g⟩ => ?_
    have h3 : ((n, g) : ℤ × (Fin b → ℤ)) =
        (n, 0) + ∑ i, g i • ((0, Pi.single i 1) : ℤ × (Fin b → ℤ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, ← Pi.single_smul,
          smul_eq_mul, mul_one, Finset.univ_sum_single]
    rw [h3]
    exact add_mem (h1 n) (sum_mem fun i _ => zsmul_mem (h2 i) (g i))
  have hgen : ∀ a ∈ s, ∀ x y : LinearMap.ker (TwistedTriple.differential G x₀ hz J w),
      (y : TwistedTriple α β z G x₀ →₀ ℤ) = Finsupp.mapDomain (TwistedTriple.shift hz hM a) x →
        e y = Finsupp.mapDomain (· + p a) (e x) := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h1 := he1 _ 1 (.inl ⟨rfl, rfl⟩) (TwistedTriple.shift hz hM (-1, 0)) fun v =>
        Prod.ext rfl (Prod.ext rfl ((congrArg (v.1.2.2 + ·) (map_zero L)).trans (add_zero _)))
      rw [show p (-1, 0) = 1 by simp [p]]
      exact h1
    · have h1 := he1 _ (k i) (.inr ⟨ψ i, _, _, (hasNormalizedDomain_iff hz (ψ i) _ _).2 ⟨rfl, rfl⟩,
        hk i, rfl⟩) (TwistedTriple.shift hz hM (-classMultiplicity (ψ i) z, Pi.single i 1)) fun v =>
        Prod.ext rfl (Prod.ext rfl (congrArg (v.1.2.2 + ·) (hψ i).symm))
      rw [show p (-classMultiplicity (ψ i) z, Pi.single i 1) = k i by simp [p, hψk]]
      exact h1
  have hval := value_eq_of_closure_eq_top (TwistedTriple.shift_zero (G := G) hz hM)
    (TwistedTriple.shift_add hz hM) hδ (e := e) (k := p) hs hgen
  -- the signs
  have hinv (x y : Gen α β) (φ : Cls α β x y) :
      ∃ ψ : Cls α β y x, (classShift z ψ).2 = -(classShift z φ).2 :=
    (exists_classShift_eq_neg hα hβ hαβ hz φ).imp fun _ h => congrArg Prod.snd h
  have hjux (x y v : Gen α β) (φ : Cls α β x y) (ψ : Cls α β y v) :
      (classShift z (juxtapose φ ψ : Cls α β x v)).2 = (classShift z φ).2 + (classShift z ψ).2 := by
    rw [classShift_juxtapose hz, Prod.snd_add]
  choose l hl using fun g => (hL (L g)).1 ⟨g, rfl⟩
  let χ : Multiplicative (Fin b → ℤ) →* ℤˣ := MonoidHom.mk' (fun g => ρ x₀ x₀ (l g.toAdd))
    fun g g' => by
      rw [← hρ]
      exact hρ' _ _ _ _ (by rw [hl, hjux, hl, hl, toAdd_mul, map_add])
  let sgn : TwistedTriple α β z G x₀ → ℤˣ := fun v => ρ x₀ v.1.1 v.2.2.choose
  have hsgn (v : TwistedTriple α β z G x₀) (φ : Cls α β x₀ v.1.1)
      (hφ : (classShift z φ).2 = v.1.2.2) : sgn v = ρ x₀ v.1.1 φ :=
    hρ' _ _ _ _ (v.2.2.choose_spec.trans hφ.symm)
  have hact (a : ℤ × (Fin b → ℤ)) (v : TwistedTriple α β z G x₀) :
      sgn (TwistedTriple.shift hz hM a v) = χ (.ofAdd a.2) * sgn v := by
    obtain ⟨φ, hφ⟩ := v.2.2
    rw [hsgn v φ hφ, hsgn (TwistedTriple.shift hz hM a v) (juxtapose (l a.2) φ)
      ((hjux _ _ _ (l a.2) φ).trans ((congrArg₂ (· + ·) (hl _) hφ).trans (add_comm _ _)))]
    exact hρ _ _ _ _ _
  have hmove (v : TwistedTriple α β z G x₀) (y : G) (φ : Cls α β v.1.1 y.1) :
      sgn (v.move hz y φ) = sgn v * ρ v.1.1 y.1 φ := by
    obtain ⟨ψ, hψ⟩ := v.2.2
    rw [hsgn v ψ hψ, hsgn (v.move hz y φ) (juxtapose ψ φ)
      ((hjux _ _ _ ψ φ).trans (congrArg (· + (classShift z φ).2) hψ))]
    exact hρ _ _ _ _ _
  refine ⟨TwistedTriple α β z G x₀, χ, TwistedTriple.differential G x₀ hz J w,
    TwistedTriple.shift hz hM (-1, 0), ⟨{
      act := fun g => TwistedTriple.shift hz hM (0, g)
      act_zero := TwistedTriple.shift_zero hz hM
      act_add := fun g g' => by
        rw [← TwistedTriple.shift_add, Prod.mk_add_mk, add_zero]
      free := fun g v h => by
        have h1 : v.1.2.2 + L g = v.1.2.2 := congrArg (fun v => v.1.2.2) h
        exact hLinj ((add_eq_left.1 h1).trans (map_zero L).symm)
      act_U := fun g => by
        rw [← TwistedTriple.shift_add, ← TwistedTriple.shift_add, add_comm]
      square := by
        refine Finsupp.lhom_ext fun v r => Finsupp.mapDomain_injective Subtype.val_injective ?_
        have h1 := TwistedTriple.lmapDomain_differential (x₀ := x₀) hz w hfin hα hβ hαβ hJ
        refine (h1 _).trans ((congrArg _ (h1 _)).trans (Eq.trans ?_ Finsupp.mapDomain_zero.symm))
        refine (congrArg (fun x => twistedDifferential α β z J w G
          (twistedDifferential α β z J w G x))
            (Finsupp.mapDomain_single (a := v) (b := r))).trans ?_
        exact twistedDifferential_sq hα hβ hαβ hz hJ w hfin (fun x hx y h => (hG x hx y).2 h)
          v.2.1 (hw _ v.2.1) v.1.2 r
      differential_act := fun g x => hδ _ x
      differential_U := hδ _
      value := e
      value_surjective := he
      value_eq_zero := he0
      value_U := fun x y h => by
        rw [hval (-1, 0) x y h, show p (-1, 0) = 1 by simp [p]]
      value_act := fun g x y h => by
        rw [hval (0, g) x y h, show p (0, g) = κ g by simp [p]]
      orbit := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2.1, trivial⟩)
      orbit_surjective := fun ⟨⟨y, hy⟩, ⟨i, hi⟩⟩ => by
        obtain ⟨ψ⟩ := (hG x₀ hx₀ y).1 hy
        exact ⟨⟨(y, i, (classShift z ψ).2), hy, ψ, rfl⟩, rfl⟩
      orbit_eq := fun v v' => by
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨⟨y, i, P⟩, hy, φ, hφ⟩ := v
          obtain ⟨⟨y', i', P'⟩, hy', φ', hφ'⟩ := v'
          obtain rfl : y = y' := congrArg (fun p => p.1.1) h
          obtain rfl : i = i' := congrArg (fun p => p.2.1) h
          obtain ⟨η, hη⟩ := hinv _ _ φ
          obtain ⟨g, hg⟩ := (hL _).2 ⟨juxtapose φ' η, rfl⟩
          rw [hjux, hη, ← sub_eq_add_neg] at hg
          refine ⟨g, Subtype.ext (Prod.ext rfl (Prod.ext (add_zero _).symm ?_))⟩
          change P' = P + L g
          rw [hg, ← show (classShift z φ).2 = P from hφ, ← show (classShift z φ').2 = P' from hφ',
            add_sub_cancel]
        · rintro ⟨g, rfl⟩
          exact Prod.ext rfl (Subtype.ext (add_zero _).symm)
      orbit_U := fun v => rfl
      sign := sgn
      sign_act := fun g v => hact (0, g) v
      sign_U := fun v => by
        rw [hact (-1, 0) v]
        exact (congrArg (· * sgn v) (map_one χ)).trans (one_mul _)
      differential_orbit := fun v => by
        let q : (TwistedTriple α β z G x₀ →₀ ℤ) →ₗ[ℤ] (G × Flavour.infinity.levels →₀ ℤ) :=
          Finsupp.linearCombination ℤ fun u =>
            Finsupp.single (⟨u.1.1, u.2.1⟩, ⟨u.1.2.1, trivial⟩) (sgn u : ℤ)
        have hq (x : TwistedTriple α β z G x₀ →₀ ℤ) : (x.sum fun u n => Finsupp.single
            ((⟨u.1.1, u.2.1⟩, ⟨u.1.2.1, trivial⟩) : G × Flavour.infinity.levels) (n * sgn u)) =
              q x := by
          simp [q, Finsupp.linearCombination_apply]
        have := fun y : G => hfin v.1.1 v.2.1 y.1 y.2
        rw [hq, TwistedTriple.differential_single]
        refine (levelDifferential_single hfin hc ⟨v.1.1, v.2.1⟩ v.1.2.1 (sgn v)).trans
          (Eq.trans (finsum_congr fun τ => ?_) (AddMonoidHom.map_finsum q.toAddMonoidHom
            (toFinite _)).symm)
        have h1 {r n m k : ℤ} (hm : m = r * n) (hk : k = sgn v * r) :
            (sgn v : ℤ) * m = 1 * n * k := by rw [hm, hk]; ring
        refine Eq.trans ?_ (Finsupp.linearCombination_single ℤ _ _).symm
        rw [Finsupp.smul_single, smul_eq_mul]
        exact congrArg₂ Finsupp.single (Prod.ext rfl (Subtype.ext (sub_eq_add_neg _ _)))
          (h1 (hw' _ _ _ _) (congrArg Units.val (hmove v τ.1 τ.2.1.1))) }⟩,
    fun h φ => ?_, fun h => MonoidHom.ext fun g => h _⟩
  obtain ⟨g, hg⟩ := (hL _).2 ⟨φ, rfl⟩
  exact (hρ' _ _ _ _ ((hl g).trans hg)).symm.trans (DFunLike.congr_fun h (.ofAdd g))

end HeegaardFloer

end
