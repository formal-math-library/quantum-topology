import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# The part of the preimage of a submanifold where a function vanishes

Let `L : E' → E` be a continuous linear map with a section, `M` a subset of `E` and `φ` a smooth
function on `E'` whose derivative does not vanish on the kernel of `L`.  Then a local equation of
`M` together with `φ` is a local equation of the part of the preimage of `M` where `φ` vanishes.
This gives the tangent spaces of this part and submersions on it.
-/

open scoped ContDiff

namespace FurtherNotions.HalfInterval

open HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Set E} {L : E' →L[ℝ] E}
  {φ : E' → ℝ} {φ' : E' →L[ℝ] ℝ} {j : E → E'} {u x : E'}

/-- A local equation of the part of the preimage of `M` where `φ` vanishes, and the kernel of its
derivative. -/
theorem exists_isLocalEquation_zeros (hφ : ContDiff ℝ ∞ φ) (hφ' : HasFDerivAt φ φ' x)
    (hj : ∀ e, L (j e) = e) (hu : L u = 0) (hφu : φ' u = 1) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M (L x) F) :
    ∃ G : E' → Fin (c + 1) → ℝ, IsLocalEquation (L ⁻¹' M ∩ {e | φ e = 0}) x G ∧
      ∀ v, fderiv ℝ G x v = 0 ↔ φ' v = 0 ∧ fderiv ℝ F (L x) (L v) = 0 := by
  obtain ⟨hFs, hs, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e) (F (L e)) : Fin (c + 1) → ℝ))
      (φ'.finCons ((fderiv ℝ F (L x)).comp L)) x :=
    HasFDerivAt.finCons hφ' ((hFs.differentiable (by simp) _).hasFDerivAt.comp x L.hasFDerivAt)
  have hv : ∀ v, φ'.finCons ((fderiv ℝ F (L x)).comp L) v =
      (Fin.cons (φ' v) (fderiv ℝ F (L x) (L v)) : Fin (c + 1) → ℝ) := fun v => by
    funext i
    cases i using Fin.cases <;> simp
  refine ⟨fun e => Fin.cons (φ e) (F (L e)), ⟨contDiff_pi.2 fun i => ?_, fun y => ?_, L ⁻¹' U,
    hU.preimage L.continuous, hxU, ?_⟩, fun v => ?_⟩
  · cases i using Fin.cases with
    | zero => simpa using hφ
    | succ i => simpa using contDiff_pi.1 (hFs.comp L.contDiff) i
  · obtain ⟨e, he⟩ := hs (Fin.tail y)
    refine ⟨j e + (y 0 - φ' (j e)) • u, ?_⟩
    rw [hd.fderiv, hv]
    simp [hj, hu, hφu, he, Fin.cons_self_tail]
  · ext z
    have := Set.ext_iff.mp hMU (L z)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at this ⊢
    rw [finCons_eq_zero_iff]
    tauto
  · rw [hd.fderiv, hv, finCons_eq_zero_iff]

/-- The tangent vectors of the part of the preimage of `M` where `φ` vanishes. -/
theorem mem_tangentSpace_zeros [CompleteSpace E] [CompleteSpace E'] (hφ : ContDiff ℝ ∞ φ)
    (hφ' : HasFDerivAt φ φ' x) (hj : ∀ e, L (j e) = e) (hu : L u = 0) (hφu : φ' u = 1)
    (hx : L x ∈ M) (hφx : φ x = 0) {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation M (L x) F)
    (v : E') :
    v ∈ tangentSpace (L ⁻¹' M ∩ {e | φ e = 0}) x ↔ φ' v = 0 ∧ L v ∈ tangentSpace M (L x) := by
  obtain ⟨G, hG, hker⟩ := exists_isLocalEquation_zeros hφ hφ' hj hu hφu hF
  rw [tangentSpace_eq_ker hG ⟨hx, hφx⟩, tangentSpace_eq_ker hF hx]
  exact hker v

/-- Submersions on the part of the preimage of `M` where `φ` vanishes: when every vector of `T'`
comes from a vector of `T` over which all vectors lift, along `L` and with the derivative of `φ`
zero. -/
theorem isSubmersiveOnAt_zeros (hφ : ContDiff ℝ ∞ φ) (hφ' : HasFDerivAt φ φ' x)
    (hj : ∀ e, L (j e) = e) (hu : L u = 0) (hφu : φ' u = 1) {d d' : ℕ}
    (hdim : d' + 1 + Module.finrank ℝ E = d + Module.finrank ℝ E')
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    {G' : Type*} [AddCommGroup G'] [Module ℝ G'] {p' : E' →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (h : IsSubmersiveOnAt d M p T (L x)) (hφx : φ x = 0)
    (hT : ∀ w' ∈ T', ∃ w ∈ T, ∀ e, p e = w → ∃ e', L e' = e ∧ φ' e' = 0 ∧ p' e' = w')
    (hmaps : ∀ e', p (L e') ∈ T → p' e' ∈ T') :
    IsSubmersiveOnAt d' (L ⁻¹' M ∩ {e | φ e = 0}) p' T' x := by
  obtain ⟨hx, c, F, hc, hF, hp, hpT⟩ := h
  obtain ⟨G, hG, hker⟩ := exists_isLocalEquation_zeros hφ hφ' hj hu hφu hF
  refine ⟨⟨hx, hφx⟩, c + 1, G, by omega, hG, fun e he => hmaps e (hp _ ((hker e).1 he).2),
    fun w' hw' => ?_⟩
  obtain ⟨w, hw, hlift⟩ := hT w' hw'
  obtain ⟨e, he, hpe⟩ := hpT w hw
  obtain ⟨e', rfl, h0, hp'⟩ := hlift e hpe
  exact ⟨e', (hker e').2 ⟨h0, he⟩, hp'⟩

end FurtherNotions.HalfInterval
