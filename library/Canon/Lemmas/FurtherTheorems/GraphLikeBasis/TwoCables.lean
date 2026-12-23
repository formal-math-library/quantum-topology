/-
Two cables that meet at a vertex.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Pairing
import Canon.Lemmas.Skein.StripGraph.Reparam

/-!
# Two cables at a vertex

At a vertex with only two coloured half-edges a state joins the two cables strand by strand.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_component_eq_of_two`: the order of the strands is the same for
  all states, and it is kept or reversed.
-/

open scoped Manifold ContDiff
open Set Metric Skein Skein.StripGraph FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An increasing permutation of the first numbers is the identity. -/
theorem eq_id_of_strictMono {n : ℕ} {τ : Fin n → Fin n} (h : StrictMono τ) : τ = id :=
  congrArg (fun e : Fin n ≃o Fin n => (e : Fin n → Fin n)) (Subsingleton.elim
    (h.orderIsoOfSurjective τ (Finite.surjective_of_injective h.injective)) (OrderIso.refl _))

/-- A decreasing permutation of the first numbers reverses them. -/
theorem eq_rev_of_strictAnti {n : ℕ} {τ : Fin n → Fin n} (h : StrictAnti τ) : τ = Fin.rev :=
  funext fun k => by
    rw [← Fin.rev_rev (τ k)]
    exact congrArg Fin.rev (congrFun (eq_id_of_strictMono (Fin.rev_strictAnti.comp h)) k)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}

/-- **Two cables at a vertex** are joined strand by strand, in one of the two orders. -/
theorem exists_component_eq_of_two {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1)
    {h h' : Fin nE × Bool} (hh : h ∈ G.halfEdges v) (hh' : h' ∈ G.halfEdges v) (hne : h ≠ h')
    (h0 : ∀ l ∈ G.halfEdges v, l ≠ h → l ≠ h' → colour l.1 = 0)
    (hc : colour h.1 = colour h'.1) :
    ∃ τ : Fin (colour h.1) → Fin (colour h.1), (τ = id ∨ τ = Fin.rev) ∧
      ∀ (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F),
        G.IsTangleState colour D C → IsCompact C → ∀ k,
          connectedComponentIn (C ∩ G.disc v) (G.endPoint colour h.1 h.2 k) ∩
            G.vertexPoints colour v =
          {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 ((τ k).cast hc)} := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
  obtain ⟨u, hu, hkinj, hcon, hcont, hcinj⟩ := G.exists_vertex_key colour hφ hinj him hd
  have hnorm := G.norm_endPoint_eq_one colour him hd
  -- the argument of a point on the end of a half-edge
  set θ : Fin nE × Bool → ℝ → ℝ := fun l s =>
    (u * Function.invFunOn φ (closedBall 0 1) (G.strip l.1 (if l.2 then 1 else 0, s))).arg
  have hθc : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hmono : ∀ l ∈ G.halfEdges v, StrictMonoOn (θ l) (Icc (-1) 1) ∨
      StrictAntiOn (θ l) (Icc (-1) 1) := fun l hl =>
    (hcont l hl).strictMonoOn_of_injOn_Icc' (by norm_num) fun s hs t ht he =>
      (hcinj l hl l hl s hs t ht he).2
  -- partners run round the disc in opposite orders
  have key : ∀ (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F),
      G.IsTangleState colour D C → IsCompact C → ∃ σ : Fin (colour h.1) → Fin (colour h.1),
        (∀ k, connectedComponentIn (C ∩ G.disc v) (G.endPoint colour h.1 h.2 k) ∩
            G.vertexPoints colour v =
          {G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 ((σ k).cast hc)}) ∧
        ∀ k l, k < l → (θ h (cableCentre _ l) - θ h (cableCentre _ k)) *
          (θ h' (cableCentre _ ((σ l).cast hc)) - θ h' (cableCentre _ ((σ k).cast hc))) < 0 := by
    intro D C hC hCc
    obtain ⟨f, hff, hf1, hf2, hfc⟩ :=
      exists_partner hC hCc hv hφ hinj him hnorm hu (fun _ => rfl) hkinj
    have hf' : ∀ k, ∃ k' : Fin (colour h.1),
        f ⟨⟨h, hh⟩, k⟩ = ⟨⟨h', hh'⟩, k'.cast hc⟩ := fun k => by
      rcases hfk : f ⟨⟨h, hh⟩, k⟩ with ⟨⟨l, hl⟩, j⟩
      have h1 : l ≠ h := fun h1 => hf1 ⟨⟨h, hh⟩, k⟩ (by rw [hfk]; exact Subtype.ext h1)
      by_cases h2 : l = h'
      · subst h2
        exact ⟨j.cast hc.symm, by simp⟩
      · exact Fin.elim0 (j.cast (h0 l hl h1 h2))
    choose σ hσ using hf'
    refine ⟨σ, fun k => by rw [hf2 ⟨⟨h, hh⟩, k⟩, hσ], fun k l hkl => ?_⟩
    have h1 := hfc ⟨⟨h, hh⟩, k⟩ ⟨⟨h, hh⟩, l⟩ (by simpa using hkl.ne') (by
      rw [hσ]
      exact fun he => hne (congrArg (fun i => i.1.1) he))
    rw [hσ, hσ] at h1
    have h2 := mul_pos_sub_of_forall_ne (hcont h hh) (hcont h' hh')
      (fun s hs t ht he => hne (hcinj h hh h' hh' s hs t ht he).1) (hθc l)
      (hθc ((σ k).cast hc)) (hθc k) (hθc ((σ l).cast hc))
    have h3 : 0 < -((θ h (cableCentre _ l) - θ h (cableCentre _ k)) *
        (θ h' (cableCentre _ ((σ l).cast hc)) - θ h' (cableCentre _ ((σ k).cast hc)))) *
        ((θ h (cableCentre _ l) - θ h' (cableCentre _ ((σ k).cast hc))) *
          (θ h (cableCentre _ k) - θ h' (cableCentre _ ((σ l).cast hc)))) := by
      refine h1.trans_eq ?_
      simp only [θ, StripGraph.endPoint]
      ring
    exact neg_pos.1 ((pos_iff_pos_of_mul_pos h3).2 h2)
  have hcl : StrictMono (cableCentre (colour h'.1)) := strictMono_cableCentre _
  have hcl' : StrictMono (cableCentre (colour h.1)) := strictMono_cableCentre _
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ : Fin (colour h.1) → Fin (colour h.1), (τ = id ∨ τ = Fin.rev) ∧
      ∀ σ : Fin (colour h.1) → Fin (colour h.1), (∀ k l, k < l →
        (θ h (cableCentre _ l) - θ h (cableCentre _ k)) * (θ h' (cableCentre _ ((σ l).cast hc)) -
          θ h' (cableCentre _ ((σ k).cast hc))) < 0) → σ = τ := by
    rcases hmono h hh with m | m <;> rcases hmono h' hh' with m' | m'
    · exact ⟨Fin.rev, Or.inr rfl, fun σ h1 => eq_rev_of_strictAnti fun k l hkl => hcl.lt_iff_lt.1
        ((m'.lt_iff_lt (hθc ((σ l).cast hc)) (hθc ((σ k).cast hc))).1 (by
          nlinarith [h1 k l hkl, m (hθc k) (hθc l) (hcl' hkl)]))⟩
    · exact ⟨id, Or.inl rfl, fun σ h1 => eq_id_of_strictMono fun k l hkl => hcl.lt_iff_lt.1
        ((m'.lt_iff_gt (hθc ((σ l).cast hc)) (hθc ((σ k).cast hc))).1 (by
          nlinarith [h1 k l hkl, m (hθc k) (hθc l) (hcl' hkl)]))⟩
    · exact ⟨id, Or.inl rfl, fun σ h1 => eq_id_of_strictMono fun k l hkl => hcl.lt_iff_lt.1
        ((m'.lt_iff_lt (hθc ((σ k).cast hc)) (hθc ((σ l).cast hc))).1 (by
          nlinarith [h1 k l hkl, m (hθc k) (hθc l) (hcl' hkl)]))⟩
    · exact ⟨Fin.rev, Or.inr rfl, fun σ h1 => eq_rev_of_strictAnti fun k l hkl => hcl.lt_iff_lt.1
        ((m'.lt_iff_gt (hθc ((σ k).cast hc)) (hθc ((σ l).cast hc))).1 (by
          nlinarith [h1 k l hkl, m (hθc k) (hθc l) (hcl' hkl)]))⟩
  refine ⟨τ, hτ, fun D C hC hCc => ?_⟩
  obtain ⟨σ, hσ, h1⟩ := key D C hC hCc
  exact hτσ σ h1 ▸ hσ

end FurtherTheorems.GraphLikeBasis
