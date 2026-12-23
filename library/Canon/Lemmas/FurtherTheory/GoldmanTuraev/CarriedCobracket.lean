import Canon.Lemmas.FurtherTheory.GoldmanTuraev.CarriedOperations
import Canon.Lemmas.GoldmanTuraev.Assembly.ExpansionOperations

/-!
# The transferred cobrackets of a group-like expansion

The continuous extension of a cobracket of loops to the completions is determined by the cobracket,
and a group-like expansion identifies the completions with series of cyclic words.  So it carries
the framed cobracket to exactly one operation on these series, and Turaev's cobracket to the same
one on the pairs of nonempty words.

## Main results

* `GoldmanTuraev.IsGroupLikeExpansion.existsUnique_carriesFramedCobracket`
* `GoldmanTuraev.CarriesFramedCobracket.carriesTuraevCobracket_iff`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

/-- A map of completions that lowers the steps by one is determined by its values on the module. -/
theorem filtrationCompletion.hom_ext {R M W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup W] [Module R W] {F : ℕ → Submodule R M} {G : ℕ → Submodule R W}
    {d d' : filtrationCompletion F →ₗ[R] filtrationCompletion G}
    (h : ∀ x, d (filtrationCompletion.of F x) = d' (filtrationCompletion.of F x))
    (hd : ∀ s m, s ∈ filtrationCompletion.filtration F m →
      d s ∈ filtrationCompletion.filtration G (m - 1))
    (hd' : ∀ s m, s ∈ filtrationCompletion.filtration F m →
      d' s ∈ filtrationCompletion.filtration G (m - 1)) : d = d' := by
  refine LinearMap.ext fun s => Subtype.ext (funext fun m => ?_)
  obtain ⟨x, hx, -⟩ := s.2 (m + 1) (m + 1)
  have hs : s - filtrationCompletion.of F x ∈ filtrationCompletion.filtration F (m + 1) :=
    sub_eq_zero.2 hx.symm
  have h1 := sub_mem (hd _ _ hs) (hd' _ _ hs)
  rw [map_sub, map_sub, h, sub_sub_sub_cancel_right] at h1
  exact sub_eq_zero.1 h1

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {N : Submodule K (LoopModule K P ⊗[K] LoopModule K P)}
  {δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ N}
  {D D' : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
  {S : Set (Cycle (Fin n) × Cycle (Fin n))}

/-- A transferred cobracket is determined on the pairs of words on which it is compared. -/
theorem CarriesModulo.apply_eq (h : CarriesModulo f N δ D S) (h' : CarriesModulo f N δ D' S)
    (hθ : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) (a : CyclicSeries K (Fin n))
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd ∈ S) : D a cd = D' a cd := by
  obtain ⟨d, hof, hdeg, hD⟩ := h
  obtain ⟨d', hof', hdeg', hD'⟩ := h'
  obtain ⟨s, rfl⟩ := (hθ.completedLoops_bijective hf).2 a
  obtain rfl := filtrationCompletion.hom_ext (fun x => (hof x).trans (hof' x).symm) hdeg hdeg'
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ ((d s).1 (cd.1.length + cd.2.length + 1))
  obtain ⟨b, rfl⟩ := N.mkQ_surjective b
  rw [← hD s _ cd hcd (Nat.lt_succ_self _) b hb, ← hD' s _ cd hcd (Nat.lt_succ_self _) b hb]

/-- A cobracket with a continuous extension is transferred, when `|θ| ⊗ |θ|` is defined on the
pairs of words on which it is compared. -/
theorem IsGroupLikeExpansion.exists_carriesModulo {f' : Goldman.FreeLoopClass P.carrier →
      CyclicSeries K (Fin n)} (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0) {T : Set (Cycle (Fin n) × Cycle (Fin n))}
    (hD' : CarriesModulo f' N δ D' T) : ∃ D, CarriesModulo f N δ D S := by
  obtain ⟨d, hof, hdeg, -⟩ := hD'
  obtain ⟨Φ, e, -⟩ := h.exists_completedLoops_equiv hf
  have hr (s m) : ∃ a, ((pairFiltration K P m).map N.mkQ).mkQ (N.mkQ a) = (d s).1 m := by
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ ((d s).1 m)
    obtain ⟨a, rfl⟩ := N.mkQ_surjective b
    exact ⟨a, hb⟩
  choose r hr using hr
  refine ⟨fun a cd => pairCoeff f cd (r (Φ.symm a) (cd.1.length + cd.2.length + 1)), d, hof, hdeg,
    fun s m cd hcd hl a ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (d s).2 m (cd.1.length + cd.2.length + 1)
  obtain ⟨b, rfl⟩ := N.mkQ_surjective b
  rw [h.pairCoeff_eq_of_mkQ hf hN (ha.trans hb.symm) hcd hl, ← e]
  beta_reduce
  rw [Φ.symm_apply_apply]
  exact h.pairCoeff_eq_of_mkQ hf hN (hb'.trans (hr s _).symm) hcd (Nat.lt_succ_self _)

/-- **A group-like expansion carries the framed cobracket to exactly one operation.** -/
theorem IsGroupLikeExpansion.existsUnique_carriesFramedCobracket (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) : ∃! D, CarriesFramedCobracket γ θ f D := by
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨v, a, hva⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, -, hu, hsum, hD⟩ := exists_isKVSolution_iteratedInverse n hva
  rw [mem_tangentialDerivations_iff] at hu
  obtain ⟨θ', hθ', -, hfit⟩ := exists_isSpecialExpansion_tanExp h.2.1 hu hsum
  obtain ⟨f', hf'⟩ := exists_isInducedMap P.classOf_surjective θ'
  obtain ⟨D, hD⟩ := h.exists_carriesModulo hf
    (fun z hz _ _ => by rw [(Submodule.mem_bot K).1 hz, map_zero])
    (hθ'.carriesFramed_divCobracket hf' hu hfit hD).2.2
  exact ⟨D, ⟨h, hf, hD⟩, fun D' hD' => funext₂ fun a cd =>
    hD'.2.2.apply_eq hD h hf a (Set.mem_univ cd)⟩

/-- **A group-like expansion carries Turaev's cobracket to exactly one operation** on the pairs of
nonempty words, the one to which it carries the framed cobracket. -/
theorem CarriesFramedCobracket.carriesTuraevCobracket_iff (h : CarriesFramedCobracket γ θ f D) :
    CarriesTuraevCobracket γ θ f D' ↔
      ∀ a cd, cd.1.length ≠ 0 → cd.2.length ≠ 0 → D' a cd = D a cd := by
  have hD := FurtherTheory.carriesTuraevCobracket_of_framed h
  refine ⟨fun h' a cd h₁ h₂ => h'.2.2.apply_eq hD.2.2 h.1 h.2.1 a ⟨h₁, h₂⟩, fun h' => ?_⟩
  obtain ⟨hθ, hf, d, hof, hdeg, hd⟩ := hD
  exact ⟨hθ, hf, d, hof, hdeg, fun s m cd hcd hl a ha =>
    (hd s m cd hcd hl a ha).trans (h' _ cd hcd.1 hcd.2).symm⟩

end GoldmanTuraev

end
