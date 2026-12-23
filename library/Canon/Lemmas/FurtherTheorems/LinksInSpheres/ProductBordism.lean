/-
A bordism whose manifold is a product with an interval is the cylinder of a diffeomorphism.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Bordisms on a product

Let the manifold of a bordism between connected closed manifolds be diffeomorphic to the product
of an interval and a manifold.  Then the incoming end fills one face of the product and the
outgoing end the other, and the collars of the ends can be made the standard ones.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_cylinder_of_product`: standard collars on a product.
* `FurtherTheorems.LinksInSpheres.exists_equiv_ofDiffeo_of_product`: such a bordism is equivalent to
  the one attached to a diffeomorphism of its ends.
-/

open Set Function Filter BordismB Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Q]

/-- The boundary of a product with an interval is made of its two faces. -/
theorem mem_boundary_iff_face
    (e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q)) (w : W.carrier) :
    w ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔ (e w).1 = ⊥ ∨ (e w).1 = ⊤ := by
  rw [← Injective.mem_set_image (f := e) e.injective, e.image_boundary (by simp),
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

/-- A connected end lies in one face. -/
theorem exists_face {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {f : A → Icc (0 : ℝ) 1}
    (hf : Continuous f) (h : ∀ x, f x = ⊥ ∨ f x = ⊤) : (∀ x, f x = ⊥) ∨ ∀ x, f x = ⊤ := by
  by_contra! hc
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hc
  have hcl : IsClopen (f ⁻¹' {⊥}) := ⟨isClosed_singleton.preimage hf, by
    have : f ⁻¹' {⊥} = (f ⁻¹' {⊤})ᶜ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
      refine ⟨fun hz h' => bot_ne_top (hz.symm.trans h'), fun hz => (h z).resolve_right hz⟩
    rw [this]
    exact (isClosed_singleton.preimage hf).isOpen_compl⟩
  rcases isClopen_iff.1 hcl with h' | h'
  · exact (h' ▸ ((h y).resolve_right hy : y ∈ f ⁻¹' {⊥}) : y ∈ (∅ : Set A))
  · exact hx (h'.symm ▸ mem_univ x : x ∈ f ⁻¹' {⊥})

/-- An end that fills a face of the product is diffeomorphic to the other factor. -/
theorem exists_diffeomorph_of_face {A X : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) A] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    {c : EuclideanHalfSpace 1 × A → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    (e : X ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q))
    {b : Icc (0 : ℝ) 1} (hb : ∀ x, (e (c (halfLineMk 0, x))).1 = b)
    (hsurj : ∀ q, ∃ x, e (c (halfLineMk 0, x)) = (b, q)) :
    ∃ F : A ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Q, ∀ x, e (c (halfLineMk 0, x)) = (b, F x) := by
  choose G hG using hsurj
  have hemb : Topology.IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hinj hc.isOpenMap
  have hs : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ fun q : Q => e.symm (b, q) :=
    e.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have he : ∀ q, c (halfLineMk 0, G q) = e.symm (b, q) := fun q => by
    rw [← hG, e.symm_apply_apply]
  have hGc : Continuous fun q => (halfLineMk 0, G q) :=
    hemb.isInducing.continuous_iff.2 (hs.continuous.congr fun q => (he q).symm)
  refine ⟨{ toFun := fun x => (e (c (halfLineMk 0, x))).2
            invFun := G
            left_inv := fun x => ?_
            right_inv := fun q => congrArg Prod.snd (hG q)
            contMDiff_toFun := contMDiff_snd.comp (e.contMDiff.comp (hc.contMDiff.comp
              (contMDiff_const.prodMk contMDiff_id)))
            contMDiff_invFun := fun q => ?_ }, fun x => Prod.ext (hb x) rfl⟩
  · have h := (hG (e (c (halfLineMk 0, x))).2).trans (Prod.ext (hb x).symm rfl)
    exact congrArg Prod.snd (hinj (e.injective h))
  · have h : ContMDiffAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ (fun q => (halfLineMk 0, G q)) q :=
      (IsLocalDiffeomorphAt.contMDiffAt_comp_iff_left (hc _) hGc.continuousAt).1
        ((hs q).congr_of_eventuallyEq (Eventually.of_forall he))
    exact contMDiffAt_snd.comp q h

/-- **A bordism on a product is a cylinder.**  The diffeomorphism onto a product with an interval
can be chosen so that the collars of the ends are the standard ones, the outgoing one read through a
diffeomorphism of the ends. -/
theorem exists_cylinder_of_product [PreconnectedSpace M.carrier] [PreconnectedSpace N.carrier]
    [Nonempty M.carrier] (e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q)) :
    ∃ (e' : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier))
      (ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier),
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        e' (W.inCollar p) = cylinderInCollar M.carrier p) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        e' (W.outCollar p) = cylinderOutCollar M.carrier (p.1, ψ.symm p.2) := by
  have hends : ∀ w, ((∃ x, W.inCollar (halfLineMk 0, x) = w) ∨
      ∃ y, W.outCollar (halfLineMk 0, y) = w) ↔ (e w).1 = ⊥ ∨ (e w).1 = ⊤ := fun w => by
    rw [← mem_boundary_iff_face, W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    rfl
  have hinc : Continuous fun x => (e (W.inCollar (halfLineMk 0, x))).1 :=
    continuous_fst.comp (e.continuous.comp W.inEnd.continuous)
  -- the incoming end lies at the bottom, after a flip
  wlog hbot : ∀ x, (e (W.inCollar (halfLineMk 0, x))).1 = ⊥ generalizing e with H
  · have htop := (exists_face hinc fun x => (hends _).1 (Or.inl ⟨x, rfl⟩)).resolve_left hbot
    let e' := e.trans (intervalFlip.prodCongr (Diffeomorph.refl (𝓡 m) Q ∞))
    have he' : ∀ w, (e' w).1 = intervalFlip (e w).1 := fun _ => rfl
    have hb : intervalFlip ⊥ = ⊤ := Subtype.ext (sub_zero 1)
    have ht : intervalFlip ⊤ = ⊥ := Subtype.ext (sub_self 1)
    refine H e' (fun w => (hends w).trans ?_) (intervalFlip.continuous.comp hinc) fun x => ?_
    · rw [he', or_comm, ← intervalFlip.injective.eq_iff (a := (e w).1) (b := ⊤),
        ← intervalFlip.injective.eq_iff (a := (e w).1) (b := ⊥)]
      exact or_congr (by rw [← ht]; rfl) (by rw [← hb]; rfl)
    · rw [he', htop, ht]
  have htop : ∀ y, (e (W.outCollar (halfLineMk 0, y))).1 = ⊤ := by
    refine (exists_face (f := fun y => (e (W.outCollar (halfLineMk 0, y))).1)
      (continuous_fst.comp (e.continuous.comp W.outEnd.continuous))
      fun y => (hends _).1 (Or.inr ⟨y, rfl⟩)).resolve_left fun h => ?_
    obtain ⟨x₀⟩ := ‹Nonempty M.carrier›
    rcases (hends (e.symm (⊤, (e (W.inCollar (halfLineMk 0, x₀))).2))).2
      (Or.inr (by rw [e.apply_symm_apply])) with ⟨x, hx⟩ | ⟨y, hy⟩
    · have := hbot x
      rw [hx, e.apply_symm_apply] at this
      exact top_ne_bot this
    · have := h y
      rw [hy, e.apply_symm_apply] at this
      exact top_ne_bot this
  obtain ⟨F, hF⟩ := exists_diffeomorph_of_face W.isLocalDiffeomorph_inCollar W.injective_inCollar e
    hbot fun q => by
      rcases (hends (e.symm (⊥, q))).2 (Or.inl (by rw [e.apply_symm_apply])) with
        ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨x, by rw [hx, e.apply_symm_apply]⟩
      · have := htop y
        rw [hy, e.apply_symm_apply] at this
        exact absurd this bot_ne_top
  obtain ⟨G, hG⟩ := exists_diffeomorph_of_face W.isLocalDiffeomorph_outCollar
    W.injective_outCollar e htop fun q => by
      rcases (hends (e.symm (⊤, q))).2 (Or.inr (by rw [e.apply_symm_apply])) with
        ⟨x, hx⟩ | ⟨y, hy⟩
      · have := hbot x
        rw [hx, e.apply_symm_apply] at this
        exact absurd this top_ne_bot
      · exact ⟨y, by rw [hy, e.apply_symm_apply]⟩
  let ψ := F.trans G.symm
  let e₁ := e.trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr F.symm)
  have hlow : ∀ x, cylinderInCollar M.carrier (halfLineMk 0, x) = (⊥, x) := fun x =>
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have hhigh : ∀ x, cylinderOutCollar M.carrier (halfLineMk 0, x) = (⊤, x) := fun x =>
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  -- the two collars made standard, one after the other
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hfix₁, -⟩ := exists_diffeomorph_comp_collar_eq (c := e₁ ∘ W.inCollar)
    (c' := cylinderInCollar M.carrier)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (W.isLocalDiffeomorph_inCollar p)
      (e₁.isLocalDiffeomorph _)) (e₁.injective.comp W.injective_inCollar)
    isLocalDiffeomorph_cylinderInCollar injective_cylinderInCollar fun x => by
      rw [hlow]
      exact (congrArg (Prod.map id F.symm) (hF x)).trans
        (Prod.ext rfl (F.symm_apply_apply x))
  have hout : ∀ y, (Φ₁ ∘ e₁ ∘ W.outCollar) (halfLineMk 0, y) = (⊤, ψ.symm y) := fun y => by
    have h : e₁ (W.outCollar (halfLineMk 0, y)) = (⊤, ψ.symm y) :=
      congrArg (Prod.map id F.symm) (hG y)
    rw [comp_apply, comp_apply, h]
    exact hfix₁ _ fun ⟨p, hp⟩ => by
      have h1 := cylinderInCollar_fst_lt p
      rw [hp] at h1
      norm_num at h1
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hfix₂, -⟩ := exists_diffeomorph_comp_collar_eq
    (c := Φ₁ ∘ e₁ ∘ W.outCollar) (c' := fun p => cylinderOutCollar M.carrier (p.1, ψ.symm p.2))
    (fun p => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (W.isLocalDiffeomorph_outCollar p) (e₁.isLocalDiffeomorph _)) (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (e₁.injective.comp W.injective_outCollar))
    (fun p => IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1)
      ∞).prodCongr ψ.symm).isLocalDiffeomorph p) (isLocalDiffeomorph_cylinderOutCollar _))
    (fun p p' h => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (injective_cylinderOutCollar h)
      exact Prod.ext h₁ (ψ.symm.injective h₂))
    fun y => (hout y).trans (hhigh _).symm
  refine ⟨e₁.trans (Φ₁.trans Φ₂), ψ, ⟨ε₁, hε₁, fun p hp => ?_⟩, ε₂, hε₂, fun p hp => hΦ₂ p hp⟩
  refine (congrArg Φ₂ (hΦ₁ p hp)).trans (hfix₂ _ fun ⟨p', hp'⟩ => ?_)
  exact Set.disjoint_left.1 disjoint_range_cylinderCollars ⟨p, rfl⟩ ⟨_, hp'⟩

/-- A bordism between connected manifolds whose manifold is a product with an interval is
equivalent to the bordism attached to a diffeomorphism of its ends. -/
theorem exists_equiv_ofDiffeo_of_product [PreconnectedSpace M.carrier]
    [PreconnectedSpace N.carrier] [Nonempty M.carrier]
    (e : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × Q)) :
    ∃ (ψ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hψ : M.orientation.Preserves N.orientation ψ),
      W.Equiv (ofDiffeo ψ hψ) := by
  obtain ⟨e', ψ, hin, hout⟩ := exists_cylinder_of_product e
  exact ⟨ψ, W.exists_equiv_ofDiffeo_of_diffeomorph e' ψ hin hout⟩

end FurtherTheorems.LinksInSpheres

end
