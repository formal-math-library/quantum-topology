import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantTransport

/-!
# Sections deformed on part of their domain

A section of a coCartesian fibration is deformed along a homotopy with coCartesian components that
is given on a simplicial subset, without being changed on a second subset disjoint from the first.

## Main results

* `LanglandsSpectral.exists_section_deformed`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- A homotopy on one part and a constant one on a disjoint part form one on both. -/
theorem exists_homotopy_sup (U V : K.Subcomplex)
    (hdisj : ∀ d (x : K.obj d), x ∈ U.obj d → x ∉ V.obj d) (a : K ⟶ X)
    (h : (U : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    ∃ g : Δ[1] ⊗ ((U ⊔ V : K.Subcomplex) : SSet.{u}) ⟶ X,
      (∀ d (x : K.obj d) (hx : x ∈ U.obj d) (t : (Δ[1] : SSet.{u}).obj d),
        g.app d (t, ⟨x, Or.inl hx⟩) = h.app d (⟨x, hx⟩, t)) ∧
      ∀ d (x : K.obj d) (hx : x ∈ V.obj d) (t : (Δ[1] : SSet.{u}).obj d),
        g.app d (t, ⟨x, Or.inr hx⟩) = a.app d x := by
  let P : ((Δ[1] : SSet.{u}) ⊗ K).Subcomplex := U.preimage (snd _ _)
  let Q : ((Δ[1] : SSet.{u}) ⊗ K).Subcomplex := V.preimage (snd _ _)
  let f : (P : SSet.{u}) ⟶ X := lift
    (Subcomplex.lift (P.ι ≫ snd _ _) (by rintro d _ ⟨z, rfl⟩; exact z.2)) (P.ι ≫ fst _ _) ≫ h
  obtain ⟨G, hG₁, hG₂⟩ := exists_desc_sup P Q f (Q.ι ≫ snd _ _ ≫ a)
    fun d z hP hQ => absurd hQ (hdisj d _ hP)
  refine ⟨Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ (U ⊔ V).ι) (by
      rintro d _ ⟨⟨t, x, hx⟩, rfl⟩
      exact hx) ≫ G, fun d x hx t => ?_, fun d x hx t => ?_⟩
  · exact hG₁ d (t, x) hx
  · exact hG₂ d (t, x) hx

/-- **A section deformed on one part and kept on another.** -/
theorem exists_section_deformed [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hi : InnerFibration p) (U V : K.Subcomplex)
    (hdisj : ∀ d (x : K.obj d), x ∈ U.obj d → x ∉ V.obj d) (b : K ⟶ S) (a : K ⟶ X)
    (ha : a ≫ p = b) (h : (U : SSet.{u}) ⊗ Δ[1] ⟶ X) (hh : h ≫ p = fst _ _ ≫ U.ι ≫ b)
    (h₀ : SSet.ι₀ ≫ h = U.ι ≫ a)
    (hE : ∀ c, IsCoCartesianEdge p
      (h.app _ ((U : SSet.{u}).σ 0 c, stdSimplex.objEquiv.symm (𝟙 _)))) :
    ∃ s : K ⟶ X, s ≫ p = b ∧ U.ι ≫ s = SSet.ι₁ ≫ h ∧ V.ι ≫ s = V.ι ≫ a ∧
      ∀ e : K _⦋1⦌, IsCoCartesianEdge p (a.app _ e) → IsCoCartesianEdge p (s.app _ e) := by
  obtain ⟨g, hU, hV⟩ := exists_homotopy_sup U V hdisj a h
  obtain ⟨l, hlp, hlg, hl₀, hlE⟩ := hp.exists_transport_of_mono (U ⊔ V).ι a (snd _ _ ≫ b) g
    (by rw [lift_snd_assoc, Category.id_comp, ha])
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨t, x, hx | hx⟩
      · exact (congrArg (p.app d) (hU d x hx t)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hh d)
            ((⟨x, hx⟩, t) : ((U : SSet.{u}) ⊗ Δ[1]).obj d))
      · exact (congrArg (p.app d) (hV d x hx t)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) x))
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨x, hx | hx⟩
      · exact (hU d x hx _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) ⟨x, hx⟩)
      · exact hV d x hx _)
    (fun c => by
      refine (congrArg (IsCoCartesianEdge p) ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (g.app (op ⦋1⦌)) (yonedaEquiv_lift_id_const c)))).mpr ?_
      obtain ⟨x, hx | hx⟩ := c
      · exact (congrArg (IsCoCartesianEdge p) (hU _ _ (U.map _ hx) _)).mpr (hE ⟨x, hx⟩)
      · refine (congrArg (IsCoCartesianEdge p) (hV _ _ (V.map _ hx) _)).mpr ?_
        exact isCoCartesianEdge_app_σ hi a x)
  refine ⟨atTime 1 K ≫ l, by rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp], ?_, ?_,
    fun e he => isCoCartesianEdge_end hi l (fun c => ?_) (hl₀.symm ▸ he)⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    let z : ((Δ[1] : SSet.{u}) ⊗ ((U ⊔ V : K.Subcomplex) : SSet.{u})).obj d :=
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app d x, ⟨x, Or.inl hx⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlg d) z).trans (hU d x hx _)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    let z : ((Δ[1] : SSet.{u}) ⊗ ((U ⊔ V : K.Subcomplex) : SSet.{u})).obj d :=
      ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app d x, ⟨x, Or.inr hx⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlg d) z).trans (hV d x hx _)
  · exact (congrArg (IsCoCartesianEdge p) ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (l.app (op ⦋1⦌)) (yonedaEquiv_lift_id_const c)))).mp (hlE c)

end LanglandsSpectral

end
