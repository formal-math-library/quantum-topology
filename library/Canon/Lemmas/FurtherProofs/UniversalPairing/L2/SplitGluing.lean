/-
Homomorphisms to a split extension that are trivial on the overlap of an open cover extend.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.HolonomyExists

/-!
# Extension of homomorphisms to a split extension

Let a space `M` be the union of two open sets `U` and `V`, and let `Γ` be a group with a
homomorphism `p` to `G` that has a section `s`.  A lift `ρ` to `Γ` of the restriction to `U` of a
homomorphism `f : π₁(M) → G` extends to a lift of `f` as soon as it is conjugate to the lift
`s ∘ f` on the loops of `U ∩ V`.

## Main results

* `Canon.ProfiniteBoundary.exists_lift_of_isOpen_union`
-/

open Set FundamentalGroup

namespace Canon.ProfiniteBoundary

/-- **Lifts to a split extension that split on the overlap extend.** -/
theorem exists_lift_of_isOpen_union {M : Type} [TopologicalSpace M] {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) [PathConnectedSpace U] {Γ G : Type}
    [Group Γ] [Group G] {p : Γ →* G} {s : G →* Γ} (hps : ∀ g, p (s g) = g) (x₀ : U)
    (f : FundamentalGroup M x₀ →* G) (ρ : FundamentalGroup U x₀ →* Γ)
    (hρ : ∀ c, p (ρ c) = f (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c))
    {j : C(↥(U ∩ V), U)} (hj : ∀ w, (j w : M) = w)
    (h : ∀ x, ∃ b, Joined b x ∧ ∃ (γ : Path (j b) x₀) (k : Γ), ∀ ℓ,
      ρ (fundamentalGroupMulEquivOfPath γ (map j b ℓ)) =
        k * s (p (ρ (fundamentalGroupMulEquivOfPath γ (map j b ℓ)))) * k⁻¹) :
    ∃ ρ' : FundamentalGroup M x₀ →* Γ, (∀ c, p (ρ' c) = f c) ∧
      (∀ c, ρ' (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c) = ρ c) ∧
      ∀ (y : V) (γ : Path (y : M) x₀), ∃ k, ∀ c ∈ range fun ℓ => fundamentalGroupMulEquivOfPath γ
        (map ⟨Subtype.val, continuous_subtype_val⟩ y ℓ), ρ' c = k * s (f c) * k⁻¹ := by
  classical
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ι' : C(V, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j' : C(↥(U ∩ V), V) := ⟨fun w => ⟨w, w.2.2⟩, by fun_prop⟩
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq_of_point (x₀ : M) f
  obtain ⟨σ₀, hσ₀⟩ := PathTransport.exists_holonomyHom_eq_of_point x₀ ρ
  -- the lift over `U`, over the transport of `f`
  obtain ⟨k, hk₀, hk⟩ := PathTransport.exists_eq_gauge_of_forall_loop (σ₀.map p) (τ.comap ι) x₀
    fun q => by
      have h1 := hρ (fromPath (Path.Homotopic.Quotient.mk q))
      rw [← hσ₀, ← hτ] at h1
      exact (inv_injective ((map_inv p _).symm.trans h1)).symm
  let σ : PathTransport U Γ := σ₀.gauge fun u => s (k u)
  have hσp : σ.map p = τ.comap ι := by
    rw [hk]
    refine PathTransport.ext' fun q => ?_
    change p ((s (k _))⁻¹ * σ₀.toFun q * s (k _)) = (k _)⁻¹ * p (σ₀.toFun q) * k _
    simp only [map_mul, map_inv, hps]
  have hσ : σ.holonomyHom x₀ = ρ := by
    refine MonoidHom.ext fun c => ?_
    rw [PathTransport.holonomyHom_gauge, hk₀, map_one, inv_one, one_mul, mul_one, hσ₀]
  let σ' : PathTransport V Γ := (τ.comap ι').map s
  have hσ' : ∀ {a b : ↥(U ∩ V)} (q : Path a b), (σ'.comap j').toFun q =
      s (p ((σ.comap j).toFun q)) := fun q => by
    have h1 : p ((σ.comap j).toFun q) = ((τ.comap ι).comap j).toFun q :=
      congrArg (fun t => (t.comap j).toFun q) hσp
    rw [h1]
    exact congrArg s (τ.toFun_congr _ _ fun t => (hj (q t)).symm)
  -- on the overlap both lifts are the same up to a gauge transformation
  obtain ⟨φ, hφ⟩ := PathTransport.exists_gauge_eq_of_conj (σ.comap j) (σ'.comap j') fun x => by
    obtain ⟨b, hb, γ, k, hk⟩ := h x
    refine ⟨b, hb, σ.toFun γ * k * (s (p (σ.toFun γ)))⁻¹, fun q => ?_⟩
    have h1 := hk (fromPath (Path.Homotopic.Quotient.mk q))
    rw [← hσ] at h1
    change (σ.toFun (γ.symm.trans ((q.map j.continuous).trans γ)))⁻¹ =
      k * s (p (σ.toFun (γ.symm.trans ((q.map j.continuous).trans γ)))⁻¹) * k⁻¹ at h1
    rw [σ.map_trans, σ.map_trans, σ.toFun_symm] at h1
    rw [hσ']
    change _ * σ.toFun (q.map j.continuous) * _ = s (p (σ.toFun (q.map j.continuous)))
    generalize σ.toFun (q.map j.continuous) = A at *
    generalize σ.toFun γ = c at *
    have h2 := congrArg (fun y => (s (p c) * k⁻¹ * y * k * (s (p c))⁻¹)⁻¹) h1
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv] at h2 ⊢
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, mul_one] at h2 ⊢
    exact h2
  -- the gauge transformation may be taken in the kernel of `p`
  let φ' : ↥(U ∩ V) → Γ := fun w => φ w * (s (p (φ w)))⁻¹
  have hφ' : ∀ {a b} (q : Path a b),
      (φ' a)⁻¹ * (σ.comap j).toFun q * φ' b = (σ'.comap j').toFun q := fun {a b} q => by
    have h1 : (φ a)⁻¹ * (σ.comap j).toFun q * φ b = _ := congrArg (fun t => t.toFun q) hφ
    rw [hσ'] at h1 ⊢
    have h2 := congrArg (fun y => s (p (φ a)) * s (p y) * (s (p (φ b)))⁻¹) h1
    simp only [map_mul, map_inv, hps, mul_assoc, mul_inv_cancel_left, mul_inv_cancel,
      mul_one] at h2
    rw [h2, ← h1]
    simp only [φ', mul_inv_rev, inv_inv, mul_assoc]
  let ψ : U → Γ := fun u => if h : (u : M) ∈ V then φ' ⟨u, u.2, h⟩ else 1
  have hψ : ∀ u, p (ψ u) = 1 := fun u => by
    by_cases h : (u : M) ∈ V
    · simp only [ψ, dif_pos h, φ', map_mul, map_inv, hps, mul_inv_cancel]
    · simp only [ψ, dif_neg h, map_one]
  obtain ⟨θ, ⟨hθU, hθV⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV (σ.gauge ψ) σ'
    fun {a b} q hq hq' => by
      have hW : ∀ t, q t ∈ U ∩ V := fun t => ⟨hq t, hq' t⟩
      have ha : a ∈ V := q.source ▸ hq' 0
      have hb : b ∈ V := q.target ▸ hq' 1
      have h1 : _ = σ'.toFun (q.subtypeMk hq') := hφ' (q.subtypeMk hW)
      have h2 : (σ.comap j).toFun (q.subtypeMk hW) = σ.toFun (q.subtypeMk hq) :=
        σ.toFun_congr _ _ fun t => Subtype.ext (hj _)
      rw [← h1, h2, PathTransport.gauge_toFun]
      simp only [ψ, dif_pos ha, dif_pos hb]
  -- it lies over the transport of `f`
  have hθ : θ.map p = τ := by
    refine (PathTransport.existsUnique_of_isOpen_union hU hV hUV (τ.comap ι) (τ.comap ι')
      fun q _ _ => τ.toFun_congr _ _ fun _ => rfl).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [← hσp]
      refine PathTransport.ext' fun q => ?_
      have h1 : p ((θ.comap ι).toFun q) = p ((σ.gauge ψ).toFun q) :=
        congrArg (fun t => p (t.toFun q)) hθU
      refine h1.trans ?_
      rw [PathTransport.gauge_toFun, map_mul, map_mul, map_inv, hψ, hψ, inv_one, one_mul, mul_one]
      rfl
    · refine PathTransport.ext' fun q => ?_
      have h1 : p ((θ.comap ι').toFun q) = p (σ'.toFun q) :=
        congrArg (fun t => p (t.toFun q)) hθV
      exact h1.trans (hps _)
  refine ⟨(MulAut.conj (ψ x₀)).toMonoidHom.comp (θ.holonomyHom x₀), fun c => ?_, fun c => ?_,
    fun y γ => ⟨ψ x₀ * (θ.toFun γ)⁻¹ * s (τ.toFun γ), ?_⟩⟩
  · have h1 : p (θ.holonomyHom x₀ c) = (θ.map p).holonomyHom x₀ c := by
      induction c using Quotient.inductionOn with
      | _ q => exact map_inv p _
    rw [← hτ, ← hθ, ← h1]
    simp [hψ]
  · have h1 : θ.holonomyHom x₀ (map ι x₀ c) = (θ.comap ι).holonomyHom x₀ c := by
      induction c using Quotient.inductionOn with
      | _ q => rfl
    have h2 := (σ.holonomyHom_gauge ψ x₀ c).symm
    rw [← hθU, ← h1, hσ] at h2
    simp [ι, ← h2, mul_assoc]
  · rintro _ ⟨ℓ, rfl⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective ℓ
    -- the holonomy of a loop that runs to `V` and back
    have hconj {H : Type} [Group H] (α : PathTransport M H) :
        α.holonomyHom x₀ (fundamentalGroupMulEquivOfPath γ (map ι' y
          (Path.Homotopic.Quotient.mk q))) =
            (α.toFun γ)⁻¹ * ((α.comap ι').toFun q)⁻¹ * α.toFun γ := by
      change (α.toFun (γ.symm.trans ((q.map ι'.continuous).trans γ)))⁻¹ = _
      rw [α.map_trans, α.map_trans, α.toFun_symm, mul_inv_rev, mul_inv_rev, inv_inv]
      rfl
    have h1 : (θ.comap ι').toFun q = s ((τ.comap ι').toFun q) := congrArg (fun t => t.toFun q) hθV
    have h2 := hconj τ
    rw [hτ] at h2
    refine (congrArg (fun a => ψ x₀ * a * (ψ x₀)⁻¹) (hconj θ)).trans
      (Eq.trans ?_ (congrArg (fun a => _ * s a * _) h2).symm)
    simp only [h1, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end Canon.ProfiniteBoundary
