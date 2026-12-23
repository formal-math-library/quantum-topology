import Canon.Lemmas.InfinityCat.LeftStraighten.TransportClassified

/-!
# Comparing a left fibration over the boundary of a simplex with its last fibre

Let `p : E ⟶ S ⊗ ∂Δ[m + 1]` be a left fibration, `q : Y ⟶ S` another one, and `a` a map over `S`
to `Y` from the part of `E` over the last vertex.  Given transports `b` of a simplicial set `X`
over `S` along the boundary of the chains out of `0`, there is an extension `A : E ⟶ Y` of `a`
over `S` such that `A ∘ b` extends to the whole cube of chains.

The map is first extended to the part over the horn `Λ[m + 1, last]` by the deformation onto the
last fibre.  The composite with `b` then lifts from the end `1` of the last coordinate to the side
over the face opposite to the last vertex, and the transport there classifies maps.

## Main results

* `SSet.leftFibrations.exists_extension_horn`: the extension to the part over the horn.
* `InfinityCat.LeftStraighten.exists_boundaryComparison`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace SSet

variable {S Y E V : SSet.{u}} {q : Y ⟶ S}

/-- Classification of maps, without parameters. -/
theorem MapsClassified.exists_comparison {π : E ⟶ S} {Eb : E.Subcomplex} {ζ : V ⟶ E}
    {Vb : V.Subcomplex} (h : MapsClassified q π Eb ζ Vb) (a : (Eb : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = Eb.ι ≫ π) (c : V ⟶ Y) (hc : c ≫ q = ζ ≫ π)
    (hca : ∀ d (v : V.obj d), v ∈ Vb.obj d → ∀ hv : ζ.app d v ∈ Eb.obj d,
      c.app d v = a.app d ⟨_, hv⟩) :
    ∃ f : E ⟶ Y, f ≫ q = π ∧ Eb.ι ≫ f = a ∧
      ∃ H : V ⊗ Δ[1] ⟶ Y, H ≫ q = fst _ _ ≫ ζ ≫ π ∧ ι₀ ≫ H = c ∧ ι₁ ≫ H = ζ ≫ f ∧
        (Vb.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ Vb.ι ≫ c := by
  let P : SSet.{u} := Δ[0]
  let Eb' := Eb.unionProd (⊥ : P.Subcomplex)
  have hmem : ∀ {d} (x : (E ⊗ P).obj d), x ∈ Eb'.obj d → x.1 ∈ Eb.obj d := fun x hx ↦
    ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).resolve_left fun h ↦ h.elim
  let t : (Eb' : SSet.{u}) ⟶ Eb :=
    Subcomplex.lift (Eb'.ι ≫ fst E P) (by rintro d _ ⟨x, rfl⟩; exact hmem _ x.2)
  obtain ⟨f, hf, hfa, H, hH, hH₀, hH₁, hHr⟩ := h P ⊥ (t ≫ a) (fst V P ≫ c)
    (by rw [Category.assoc, ha]; rfl) (by rw [Category.assoc, hc])
    (fun d w hw hw' ↦ hca d w.1
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hw).resolve_left fun h ↦ h.elim) (hmem _ hw'))
  let sE : E ⟶ E ⊗ P := lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E)
  let sV : V ⟶ V ⊗ P := lift (𝟙 V) (stdSimplex.isTerminalObj₀.from V)
  refine ⟨sE ≫ f, by rw [Category.assoc, hf, lift_fst_assoc, Category.id_comp], ?_,
    (sV ▷ Δ[1]) ≫ H, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg (fun φ : (Eb' : SSet.{u}) ⟶ Y ↦ φ.app d ⟨sE.app d x.1,
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩) hfa
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]
  · rw [← Category.assoc, ι₀_comp, Category.assoc, hH₀, lift_fst_assoc, Category.id_comp]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, hH₁]
    exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ congrArg (f.app d)
      (Prod.ext rfl (congrArg (fun φ : V ⟶ P ↦ φ.app d v)
        (stdSimplex.isTerminalObj₀.hom_ext (sV ≫ snd V P) (ζ ≫ sE ≫ snd E P))))
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨v, τ⟩ ↦ ?_
    exact congrArg (fun φ : ((Vb.unionProd (⊥ : P.Subcomplex) : SSet.{u}) ⊗ Δ[1]) ⟶ Y ↦
      φ.app d (⟨sV.app d v.1, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr v.2)⟩, τ)) hHr

namespace leftFibrations

/-- A map on the end `1` and on the part over `Vb`, constant over `S` in the interval, lifts to
`V ⊗ Δ[1]`. -/
theorem exists_lift_end_one (hq : leftFibrations q) (Vb : V.Subcomplex) (h : V ⟶ S)
    (g : (Vb.unionProd (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Y)
    (hg : g ≫ q = (Vb.unionProd (stdSimplex.face {1})).ι ≫ fst _ _ ≫ h) :
    ∃ L : V ⊗ Δ[1] ⟶ Y, L ≫ q = fst _ _ ≫ h ∧
      ∀ d x (hx : x ∈ (Vb.unionProd (stdSimplex.face {1})).obj d), L.app d x = g.app d ⟨x, hx⟩ := by
  let T := Vb.unionProd (stdSimplex.face {1} : (Δ[1] : SSet.{u}).Subcomplex)
  have hT : ∀ {d} (x : (T : SSet.{u}).obj d), q.app d (g.app d x) = h.app d x.1.1 :=
    fun {d} x ↦ congrArg (fun φ : (T : SSet.{u}) ⟶ S ↦ φ.app d x) hg
  obtain ⟨L, hL, hLu, hL₁⟩ := hq.exists_homotopy_lift_one_of_const Vb.ι h
    (Subcomplex.lift (Vb.ι ▷ Δ[1]) (B := T) (by
      rintro d _ ⟨x, rfl⟩; exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.1.2)) ≫ g)
    (Subcomplex.lift ι₁ (B := T) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (const_mem_face.{u} 1 d))) ≫ g)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hT _)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hT _) rfl
  refine ⟨L, hL, fun d ⟨v, τ⟩ hx ↦ ?_⟩
  obtain hτ | hv := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
  · have e := eq_const_of_mem_face hτ
    subst e
    exact congrArg (fun φ : V ⟶ Y ↦ φ.app d v) hL₁
  · exact congrArg (fun φ : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨v, hv⟩, τ)) hLu

/-- A map out of `V ⊗ Δ[1]` over a map constant in the interval can be changed at the end `0` by a
homotopy relative to `Vb`, keeping the end `1` and the part over `Vb`. -/
theorem exists_change_end_zero (hq : leftFibrations q) (Vb : V.Subcomplex) (h : V ⟶ S)
    (L H : V ⊗ Δ[1] ⟶ Y) (hL : L ≫ q = fst _ _ ≫ h) (hH : H ≫ q = fst _ _ ≫ h)
    (hH₀ : ι₀ ≫ H = ι₀ ≫ L) (hHr : (Vb.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ Vb.ι ≫ ι₀ ≫ L) :
    ∃ w : V ⊗ Δ[1] ⟶ Y, w ≫ q = fst _ _ ≫ h ∧ ι₀ ≫ w = ι₁ ≫ H ∧
      ∀ d (x : (V ⊗ Δ[1]).obj d), x ∈ (Vb.unionProd (stdSimplex.face {1})).obj d →
        w.app d x = L.app d x := by
  let M := Vb.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let T₀ : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (stdSimplex.face {0}).preimage (fst _ _ ≫ M.ι ≫ snd _ _)
  let T₁ : ((M : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (Vb.unionProd (stdSimplex.face {1})).preimage (fst _ _ ≫ M.ι)
  have hcov : ∀ d (x : ((M : SSet.{u}) ⊗ Δ[1]).obj d), x ∈ T₀.obj d ∨ x ∈ T₁.obj d := fun d x ↦ by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 x.1.2
    · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id fun h ↦
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  obtain ⟨u, huH, huL⟩ := exists_piecewise T₀ T₁ hcov
    (T₀.ι ≫ ((M.ι ≫ fst _ _) ▷ Δ[1]) ≫ H) (T₁.ι ≫ fst _ _ ≫ M.ι ≫ L)
    (fun d ⟨⟨⟨v, τ⟩, hx⟩, ρ⟩ h₀ h₁ ↦ by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h₁
      · exact absurd h₀ (notMem_face_zero_of_mem_face_one h)
      · have e := eq_const_of_mem_face h₀
        change τ = _ at e
        subst e
        exact congrArg (fun φ : (Vb : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨v, h⟩, ρ)) hHr)
  obtain ⟨L₂, hL₂, hL₂u, hL₂₀⟩ := hq.exists_homotopy_lift M.ι (fst _ _ ≫ fst _ _ ≫ h) u L
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      obtain hx | hx := hcov d x
      · refine (congrArg (q.app d) (huH d x hx)).trans ?_
        exact congrArg (fun φ : V ⊗ Δ[1] ⟶ S ↦ φ.app d (x.1.1.1, x.2)) hH
      · refine (congrArg (q.app d) (huL d x hx)).trans ?_
        exact congrArg (fun φ : V ⊗ Δ[1] ⟶ S ↦ φ.app d x.1.1) hL)
    (by rw [hL, ι₀_fst_assoc])
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨v, τ⟩, hx⟩ ↦ by
      obtain h | h := hcov d (⟨(v, τ), hx⟩, stdSimplex.const 1 0 d)
      · refine Eq.trans ?_ (huH d _ h).symm
        have e := eq_const_of_mem_face h
        change τ = _ at e
        subst e
        exact (congrArg (fun φ : V ⟶ Y ↦ φ.app d v) hH₀).symm
      · exact (huL d _ h).symm)
  have hM : ∀ {d} (x : (M : SSet.{u}).obj d),
      L₂.app d (x.1, stdSimplex.const 1 1 d) = u.app d (x, stdSimplex.const 1 1 d) := fun {d} x ↦
    congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (x, stdSimplex.const 1 1 d)) hL₂u
  refine ⟨ι₁ ≫ L₂, by rw [Category.assoc, hL₂, ι₁_fst_assoc], ?_, fun d x hx ↦ ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    refine (hM ⟨(v, stdSimplex.const 1 0 d), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))⟩).trans ?_
    exact huH d (⟨(v, stdSimplex.const 1 0 d), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))⟩,
      stdSimplex.const 1 1 d) (const_mem_face.{u} 0 d)
  · refine (hM ⟨x, (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp
        (fun h ↦ (mem_boundary_one_iff_mem_face _).2 (Or.inr h)) id)⟩).trans ?_
    exact huL d (⟨x, (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp
        (fun h ↦ (mem_boundary_one_iff_mem_face _).2 (Or.inr h)) id)⟩,
      stdSimplex.const 1 1 d) hx

/-- The part of a left fibration over a simplicial subset of the base is left over it. -/
theorem leftFibrations_fromPreimage {B : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p)
    (A : B.Subcomplex) : leftFibrations (A.fromPreimage p) := by
  intro Z W i hi
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have := hp _ hi
  have sq' : CommSq (top ≫ (A.preimage p).ι) i p (bot ≫ A.ι) :=
    ⟨by rw [Category.assoc, ← Subcomplex.fromPreimage_ι, reassoc_of% sq.w]⟩
  have hl : Subcomplex.range sq'.lift ≤ A.preimage p := by
    rintro d _ ⟨w, rfl⟩
    change p.app d (sq'.lift.app d w) ∈ A.obj d
    rw [show p.app d (sq'.lift.app d w) = (bot.app d w).1 from
      congrArg (fun φ : W ⟶ B ↦ φ.app d w) sq'.fac_right]
    exact (bot.app d w).2
  refine ⟨⟨⟨Subcomplex.lift sq'.lift hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (A.preimage p).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono A.ι, Category.assoc, Subcomplex.fromPreimage_ι, Subcomplex.lift_ι_assoc,
      sq'.fac_right]

variable {m : ℕ}

/-- Maps over `S` into a left fibration extend from the part over the last vertex of a left
fibration over `S ⊗ ∂Δ[m + 1]` to its part over the horn `Λ[m + 1, m + 1]`. -/
theorem exists_extension_horn {p : E ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u})} (hp : leftFibrations p)
    (hq : leftFibrations q)
    (a : ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι ≫ p ≫ fst _ _) :
    ∃ r : ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage
        (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}) ⟶ Y,
      r ≫ q = ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage
        (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι ≫ p ≫ fst _ _ ∧
      ∀ d (x : E.obj d) hx hx', r.app d ⟨x, hx⟩ = a.app d ⟨x, hx'⟩ := by
  let Lm : (Δ[m + 1] : SSet.{u}).Subcomplex := Λ[m + 1, Fin.last (m + 1)]
  have hLm : ∀ {d} (x : (Δ[m + 1] : SSet.{u}).obj d), x ∈ Lm.obj d →
      x ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := fun {d} x hx h ↦ by
    rw [mem_horn_iff] at hx
    exact hx (by rw [h.range_eq, Set.univ_union])
  have hlast : ∀ {d} (x : (Δ[m + 1] : SSet.{u}).obj d), x ∈ (lastVertex (m + 1)).obj d →
      x ∈ Lm.obj d := fun {d} x hx ↦ by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨0, fun h ↦ h.elim (fun ⟨l, hl⟩ ↦ ?_) (Fin.succ_ne_zero (Fin.last m)).symm⟩
    exact Fin.succ_ne_zero (Fin.last m) ((hx l).symm.trans hl)
  let B := S ⊗ (∂Δ[m + 1] : SSet.{u})
  let Bh : B.Subcomplex := Lm.preimage (snd _ _ ≫ ∂Δ[m + 1].ι)
  let p' : ((Bh.preimage p : E.Subcomplex) : SSet.{u}) ⟶ (Bh : SSet.{u}) := Bh.fromPreimage p
  let st : (Bh : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m + 1] :=
    ((Bh.ι ≫ snd _ _ ≫ ∂Δ[m + 1].ι) ▷ Δ[1]) ≫ toLastVertex (m + 1)
  have hst : ∀ {d} (z : ((Bh : SSet.{u}) ⊗ Δ[1]).obj d), st.app d z ∈ Lm.obj d := fun z ↦
    toLastVertex_mem_horn _ z.1.2 _
  let K : (Bh : SSet.{u}) ⊗ Δ[1] ⟶ (Bh : SSet.{u}) :=
    Subcomplex.lift (lift (fst _ _ ≫ Bh.ι ≫ fst _ _)
      (Subcomplex.lift st (by rintro d _ ⟨z, rfl⟩; exact hLm _ (hst z))))
      (by rintro d _ ⟨z, rfl⟩; exact hst z)
  have k₀ : ι₀ ≫ K = 𝟙 _ := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change K.app d (z, stdSimplex.const 1 0 d) = z
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact congrArg (fun φ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] ↦ φ.app d z.1.2.1)
      (ι₀_toLastVertex (m + 1))
  let B₀ : (Bh : SSet.{u}).Subcomplex :=
    (lastVertex (m + 1)).preimage (Bh.ι ≫ snd _ _ ≫ ∂Δ[m + 1].ι)
  have hB₀ : (B₀.ι ▷ Δ[1]) ≫ K = fst _ _ ≫ B₀.ι :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change K.app d (z.1.1, z.2) = z.1.1
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (toLastVertex_of_mem _ z.1.2 _)))
  have k₁ : Subcomplex.range (ι₁ ≫ K) ≤ B₀ := by
    rintro d _ ⟨z, rfl⟩ l
    exact if_neg (t := stdSimplex.asOrderHom z.1.2.1 l) (show ¬((1 : Fin 2) = 0) by decide)
  obtain ⟨H, hH, hH₀, hHu, hH₁⟩ :=
    (hp.leftFibrations_fromPreimage Bh).exists_lift_deformation K k₀ B₀ hB₀ k₁
  let t : ((B₀.preimage p' : Subcomplex _) : SSet.{u}) ⟶
      ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}) :=
    Subcomplex.lift ((B₀.preimage p').ι ≫ (Bh.preimage p).ι)
      (by rintro d _ ⟨z, rfl⟩; exact z.2)
  obtain ⟨r, hr, hra⟩ := hq.exists_extension_of_verticalDeformation
    ((Bh.preimage p).ι ≫ p ≫ fst _ _) (B₀.preimage p').ι H
    (by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact congrArg (fun φ : ((Bh.preimage p : E.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶
        (Bh : SSet.{u}) ↦ (φ.app d z).1.1) hH)
    hH₀ (fst _ _) hHu.symm (Subcomplex.lift _ hH₁) (Subcomplex.lift_ι _ _) (t ≫ a)
    (by rw [Category.assoc, ha]; rfl)
  exact ⟨r, hr, fun d x hx hx' ↦
    congrArg (fun φ : ((B₀.preimage p' : Subcomplex _) : SSet.{u}) ⟶ Y ↦
      φ.app d ⟨⟨x, hx⟩, hx'⟩) hra⟩

end leftFibrations

end SSet

namespace InfinityCat.LeftStraighten

variable {S Y E : SSet.{u}} {m : ℕ}

/-- Collapsing the last two vertices identifies the face opposite to the last vertex with
`Δ[m]`. -/
theorem isIso_collapseLast_lastFace (m : ℕ) :
    IsIso ((lastFace.{u} m).ι ≫ collapseLast m) := by
  have hr : Subcomplex.range (stdSimplex.δ (Fin.last (m + 1))) ≤ lastFace.{u} m := by
    rintro d _ ⟨y, rfl⟩
    refine (mem_lastFace_iff _).2 fun l ↦ ?_
    exact Fin.succAbove_ne _ _
  refine ⟨Subcomplex.lift _ hr, ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (out.stdSimplex_ext fun l ↦ ?_)
    refine (?_ : (Fin.last (m + 1)).succAbove _ = _).trans (castSucc_collapseLast x.2 l)
    rw [Fin.succAbove_last]
    rfl
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      out.stdSimplex_ext fun l ↦ ?_
    change (Fin.last m).predAbove ((Fin.last (m + 1)).succAbove _) = _
    rw [Fin.succAbove_last, Fin.predAbove_castSucc_of_le _ _ (Fin.le_last _)]
    rfl

/-- The part of `S ⊗ ∂Δ[m + 1]` over the face opposite to the last vertex as `S ⊗ Δ[m]`. -/
noncomputable def faceChart (S : SSet.{u}) (m : ℕ) :
    (((lastFace m).preimage (snd S (∂Δ[m + 1] : SSet.{u}) ≫ ∂Δ[m + 1].ι) : Subcomplex _) :
      SSet.{u}) ⟶ S ⊗ Δ[m] :=
  Subcomplex.ι _ ≫ (S ◁ (∂Δ[m + 1].ι ≫ collapseLast m))

/-- The face opposite to the last vertex of the boundary is `Δ[m]`. -/
theorem isIso_faceChart (S : SSet.{u}) (m : ℕ) : IsIso (faceChart S m) := by
  let Bf : (S ⊗ (∂Δ[m + 1] : SSet.{u})).Subcomplex :=
    (lastFace m).preimage (snd _ _ ≫ ∂Δ[m + 1].ι)
  let κ := faceChart S m
  have := isIso_collapseLast_lastFace.{u} m
  let δ' := inv ((lastFace.{u} m).ι ≫ collapseLast m)
  have hle : ∀ {d} (y : (lastFace.{u} m : SSet.{u}).obj d),
      y.1 ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := fun {d} y h ↦ by
    obtain ⟨l, hl⟩ := h (Fin.last (m + 1))
    exact (mem_lastFace_iff _).1 y.2 l hl
  have h₁ : ∀ {d} (y : (lastFace.{u} m : SSet.{u}).obj d),
      δ'.app d ((collapseLast m).app d y.1) = y := fun {d} y ↦
    congrArg (fun φ : (lastFace.{u} m : SSet.{u}) ⟶ lastFace m ↦ φ.app d y)
      (IsIso.hom_inv_id ((lastFace.{u} m).ι ≫ collapseLast m))
  let κ' : S ⊗ Δ[m] ⟶ (Bf : SSet.{u}) :=
    Subcomplex.lift (lift (fst _ _) (Subcomplex.lift (snd _ _ ≫ δ' ≫ (lastFace m).ι)
      (by rintro d _ ⟨y, rfl⟩; exact hle _))) (by rintro d _ ⟨y, rfl⟩; exact (δ'.app d y.2).2)
  refine ⟨κ', ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    change κ'.app d (κ.app d y) = y
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact congrArg (fun w : (lastFace.{u} m : SSet.{u}).obj d ↦ w.1) (h₁ ⟨y.1.2.1, y.2⟩)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    change κ.app d (κ'.app d y) = y
    exact Prod.ext rfl (congrArg (fun φ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ↦ φ.app d y.2)
      (IsIso.inv_hom_id ((lastFace.{u} m).ι ≫ collapseLast m)))

/-- A boundary chain, or one at the end `1` of the last coordinate, lies over the horn. -/
theorem maxMap_succIso_inv_mem_horn {d : SimplexCategoryᵒᵖ} (t : (out.{u} (0 : Fin (m + 1))).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d)
    (h : τ ∈ (stdSimplex.face {1}).obj d ∨ t ∈ (out.boundary m).obj d) :
    (out.maxMap 0).app d ((out.succIso m).inv.app d (t, τ)) ∈
      (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ Fin.last (m + 1) ∧
      ∀ j, out.maxHom ((out.succIso m).inv.app d (t, τ)) j ≠ k := by
    obtain hτ | ht := h
    · refine ⟨0, (Fin.succ_ne_zero (Fin.last m)).symm, fun j ↦ ?_⟩
      rw [out.maxHom_succIso_inv_one t τ j ((mem_face_singleton_iff _ _).1 hτ j)]
      exact Fin.succ_ne_zero (Fin.last m)
    · exact out.exists_maxHom_succIso_inv_ne t ht τ
  exact ⟨k, fun hk'' ↦ hk''.elim (fun ⟨j, hj⟩ ↦ hk' j hj) fun h ↦ hk h⟩

/-- The boundary consists of the horn at the last vertex and the face opposite to it. -/
theorem mem_horn_or_mem_lastFace {d : SimplexCategoryᵒᵖ} {x : (Δ[m + 1] : SSet.{u}).obj d}
    (hx : x ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d) :
    x ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d ∨
      x ∈ (lastFace m).obj d := by
  obtain ⟨k, hk⟩ := not_forall.1 hx
  by_cases hk' : k = Fin.last (m + 1)
  · exact Or.inr ((mem_lastFace_iff _).2 fun l hl ↦ hk ⟨l, hl.trans hk'.symm⟩)
  · rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    exact Or.inl ⟨k, fun h' ↦ h'.elim hk hk'⟩

/-- In the face opposite to the last vertex, the boundary of `Δ[m]` is the part in the horn. -/
theorem collapseLast_mem_boundary_iff {d : SimplexCategoryᵒᵖ} {x : (Δ[m + 1] : SSet.{u}).obj d}
    (hx : x ∈ (lastFace m).obj d) :
    (collapseLast m).app d x ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj d ↔
      x ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := not_forall.1 h
    refine ⟨k.castSucc, fun h' ↦ h'.elim (fun ⟨l, hl⟩ ↦ hk ⟨l, ?_⟩)
      fun h'' ↦ Fin.castSucc_ne_last k h''⟩
    exact Fin.castSucc_injective _ ((castSucc_collapseLast hx l).trans hl)
  · rintro ⟨k, hk⟩ h
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hk
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.2 hk.2
    obtain ⟨l, hl⟩ := h c
    exact hk.1 l ((castSucc_collapseLast hx l).symm.trans (congrArg Fin.castSucc hl))

/-- Transports at the end `0` classify maps out of the part over the face opposite to the last
vertex, relative to its part over the horn. -/
theorem mapsClassified_lastFace {q : Y ⟶ S} (hq : SSet.leftFibrations q)
    {p : E ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u})} (hp : SSet.leftFibrations p) {X : SSet.{u}} {f : X ⟶ S}
    (ζ₀ : X ⊗ out.{u} (0 : Fin (m + 1)) ⟶
      ((lastFace m).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}))
    (hζ₀ : ∀ d (x : X.obj d) (t : (out.{u} (0 : Fin (m + 1))).obj d),
      (p ≫ S ◁ ∂Δ[m + 1].ι).app d (ζ₀.app d (x, t)).1 = (f.app d x,
        (out.maxMap 0).app d ((out.succIso m).inv.app d (t, stdSimplex.const 1 0 d))))
    (hbij : ∀ d (y : E.obj d),
      ((p ≫ S ◁ ∂Δ[m + 1].ι).app d y).2 = stdSimplex.const (m + 1) 0 d →
      ∃! x, (ζ₀.app d (x, out.single 0 d)).1 = y) :
    SSet.MapsClassified q (((lastFace m).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι ≫ p ≫ fst _ _)
      (((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage
          (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).preimage
        ((lastFace m).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι)
      ζ₀ ((out.boundary m).preimage (snd _ _)) := by
  let Bf : (S ⊗ (∂Δ[m + 1] : SSet.{u})).Subcomplex :=
    (lastFace m).preimage (snd _ _ ≫ ∂Δ[m + 1].ι)
  have := isIso_faceChart S m
  let pf : ((lastFace m).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}) ⟶ S ⊗ Δ[m] :=
    Bf.fromPreimage p ≫ faceChart S m
  have hpf : SSet.leftFibrations pf :=
    (MorphismProperty.cancel_right_of_respectsIso SSet.leftHornInclusions.{u}.rlp _ _).2
      (hp.leftFibrations_fromPreimage Bf)
  have key := mapsClassified_transport hq hpf ζ₀ (f := f)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ by
      change ((((p ≫ S ◁ ∂Δ[m + 1].ι).app d (ζ₀.app d (x, t)).1).1,
          (collapseLast m).app d ((p ≫ S ◁ ∂Δ[m + 1].ι).app d (ζ₀.app d (x, t)).1).2) :
          (S ⊗ (Δ[m] : SSet.{u})).obj d) = _
      rw [hζ₀]
      refine Prod.ext rfl (out.stdSimplex_ext fun l ↦ ?_)
      change (Fin.last m).predAbove (out.maxHom _ l) = out.maxHom t l
      rw [out.maxHom_succIso_inv_zero, Fin.predAbove_castSucc_of_le _ _ (Fin.le_last _)])
    (fun {d} y hy ↦ by
      obtain ⟨x, hx, hu⟩ := hbij d y.1 (out.stdSimplex_ext fun l ↦
        (castSucc_collapseLast y.2 l).symm.trans
          (congrArg (fun t ↦ (stdSimplex.asOrderHom t l).castSucc) hy))
      exact ⟨x, Subtype.ext hx, fun x' hx' ↦ hu x' (congrArg Subtype.val hx')⟩)
  have hEb : (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).preimage (pf ≫ snd _ _) =
      ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage
        (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).preimage
          ((lastFace m).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι := by
    ext d y
    exact collapseLast_mem_boundary_iff y.2
  rw [hEb] at key
  exact key

/-- **Comparison with the last fibre**: an extension of `a` to all of a left fibration over the
boundary whose composite with the given transports extends to the cube of chains out of `0`,
vertically in the last coordinate. -/
theorem exists_boundaryComparison {q : Y ⟶ S} (hq : SSet.leftFibrations q)
    {p : E ⟶ S ⊗ (∂Δ[m + 1] : SSet.{u})} (hp : SSet.leftFibrations p)
    (a : ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι) : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι ≫ p ≫ fst _ _)
    {X : SSet.{u}} {f : X ⟶ S}
    (b : (((out.boundary m).preimage (snd X _)).unionProd ∂Δ[1] : SSet.{u}) ⟶ E)
    (hb : ∀ d (x : X.obj d) (t : (out.{u} (0 : Fin (m + 1))).obj d)
      (τ : (Δ[1] : SSet.{u}).obj d) h, (p ≫ S ◁ ∂Δ[m + 1].ι).app d (b.app d ⟨((x, t), τ), h⟩) =
        (f.app d x, (out.maxMap 0).app d ((out.succIso m).inv.app d (t, τ))))
    (hbij : ∀ d (y : E.obj d),
      ((p ≫ S ◁ ∂Δ[m + 1].ι).app d y).2 = stdSimplex.const (m + 1) 0 d →
      ∃! x, ∀ h, b.app d ⟨((x, out.single 0 d), stdSimplex.const 1 0 d), h⟩ = y) :
    ∃ A : E ⟶ Y, A ≫ q = p ≫ fst _ _ ∧
      ((lastVertex (m + 1)).preimage (p ≫ snd _ _ ≫ ∂Δ[m + 1].ι)).ι ≫ A = a ∧
      ∃ w : (X ⊗ out.{u} (0 : Fin (m + 1))) ⊗ Δ[1] ⟶ Y,
        w ≫ q = fst _ _ ≫ fst _ _ ≫ f ∧
        (((out.boundary m).preimage (snd X _)).unionProd ∂Δ[1]).ι ≫ w = b ≫ A := by
  obtain ⟨r, hr, hra⟩ := hp.exists_extension_horn hq a ha
  let V := X ⊗ out.{u} (0 : Fin (m + 1))
  let Vb : V.Subcomplex := (out.boundary m).preimage (snd X _)
  let M := Vb.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let T₁ : (V ⊗ Δ[1] : SSet.{u}).Subcomplex := Vb.unionProd (stdSimplex.face {1})
  let s : E ⟶ Δ[m + 1] := p ≫ snd _ _ ≫ ∂Δ[m + 1].ι
  let Eh : E.Subcomplex :=
    (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage s
  let Ef : E.Subcomplex := (lastFace m).preimage s
  -- the end `1` and the boundary side lie over the horn
  have hT₁ : T₁ ≤ M := fun d x hx ↦ (Subcomplex.mem_unionProd_iff _ _ _).2
    (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp
      (fun h ↦ (mem_boundary_one_iff_mem_face _).2 (Or.inr h)) id)
  have hT₁h : Subcomplex.range (Subcomplex.homOfLE hT₁ ≫ b) ≤ Eh := by
    rintro d _ ⟨⟨⟨⟨x, t⟩, τ⟩, hx⟩, rfl⟩
    change ((p ≫ S ◁ ∂Δ[m + 1].ι).app d (b.app d ⟨((x, t), τ), hT₁ d hx⟩)).2 ∈
      (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d
    rw [hb]
    exact maxMap_succIso_inv_mem_horn t τ ((Subcomplex.mem_unionProd_iff _ _ _).1 hx)
  obtain ⟨L, hL, hLb⟩ := hq.exists_lift_end_one Vb (fst _ _ ≫ f)
    (Subcomplex.lift (Subcomplex.homOfLE hT₁ ≫ b) hT₁h ≫ r)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun (x : (T₁ : SSet.{u}).obj d) ↦ by
      refine (congrArg (fun φ : (Eh : SSet.{u}) ⟶ S ↦
        φ.app d ((Subcomplex.lift (Subcomplex.homOfLE hT₁ ≫ b) hT₁h).app d x)) hr).trans ?_
      exact congrArg Prod.fst (hb d x.1.1.1 x.1.1.2 x.1.2 (hT₁ d x.2)))
  -- the transport at the end `0`
  have hM₀ : ∀ {d} (v : V.obj d), ((v, stdSimplex.const 1 0 d) : (V ⊗ Δ[1]).obj d) ∈ M.obj d :=
    fun {d} v ↦ (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))
  let b₀ : V ⟶ E := Subcomplex.lift ι₀ (B := M) (by rintro d _ ⟨v, rfl⟩; exact hM₀ v) ≫ b
  have hb₀ : Subcomplex.range b₀ ≤ Ef := by
    rintro d _ ⟨⟨x, t⟩, rfl⟩
    refine (mem_lastFace_iff _).2 fun l ↦ ?_
    change stdSimplex.asOrderHom ((p ≫ S ◁ ∂Δ[m + 1].ι).app d
      (b.app d ⟨((x, t), stdSimplex.const 1 0 d), hM₀ (x, t)⟩)).2 l ≠ _
    rw [hb]
    exact (out.maxHom_succIso_inv_zero t l).trans_ne (Fin.castSucc_ne_last _)
  have key := mapsClassified_lastFace hq hp (Subcomplex.lift b₀ hb₀) (f := f)
    (fun d x t ↦ hb d x t _ (hM₀ (x, t)))
    (fun d y hy ↦ (hbij d y hy).elim fun x hx hu ↦ ⟨x, hx _, fun x' hx' ↦ hu x' fun _ ↦ hx'⟩)
  let ζ₀ : V ⟶ (Ef : SSet.{u}) := Subcomplex.lift b₀ hb₀
  let π₀ : (Ef : SSet.{u}) ⟶ S := Ef.ι ≫ p ≫ fst _ _
  let Eb : (Ef : SSet.{u}).Subcomplex := Eh.preimage Ef.ι
  have ha₀ : (Eh.fromPreimage Ef.ι ≫ r) ≫ q = Eb.ι ≫ π₀ := by
    rw [Category.assoc, hr, Subcomplex.fromPreimage_ι_assoc]
  have e₀ : ∀ {d} (v : V.obj d),
      (ζ₀.app d v).1 = b.app d ⟨(v, stdSimplex.const 1 0 d), hM₀ v⟩ := fun _ ↦ rfl
  have hc₀ : (ι₀ ≫ L) ≫ q = ζ₀ ≫ π₀ := by
    rw [Category.assoc, hL, ι₀_fst_assoc]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    change f.app d v.1 = ((p ≫ S ◁ ∂Δ[m + 1].ι).app d (ζ₀.app d v).1).1
    rw [e₀]
    exact (congrArg Prod.fst (hb d v.1 v.2 _ (hM₀ v))).symm
  have hca₀ : ∀ d (v : V.obj d), v ∈ Vb.obj d → ∀ hv : ζ₀.app d v ∈ Eb.obj d,
      (ι₀ ≫ L).app d v = (Eh.fromPreimage Ef.ι ≫ r).app d ⟨ζ₀.app d v, hv⟩ := fun d v hv hv' ↦ by
    refine (hLb d (v, stdSimplex.const 1 0 d)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hv))).trans ?_
    exact congrArg (r.app d) (Subtype.ext (e₀ v).symm)
  obtain ⟨g, hg, hga, H, hH, hH₀, hH₁, hHr⟩ :=
    MapsClassified.exists_comparison (π := π₀) (Eb := Eb) (ζ := ζ₀) (Vb := Vb) key
      (Eh.fromPreimage Ef.ι ≫ r) ha₀ (ι₀ ≫ L) hc₀ hca₀
  -- the map out of `E`
  obtain ⟨A, hAr, hAg⟩ :=
    exists_piecewise Eh Ef (fun d x ↦ mem_horn_or_mem_lastFace (p.app d x).2.2)
    r g fun d x hh hf ↦
      (congrArg (fun φ : ((Eh.preimage Ef.ι : Subcomplex _) : SSet.{u}) ⟶ Y ↦
        φ.app d ⟨⟨x, hf⟩, hh⟩) hga).symm
  have hA : A ≫ q = p ≫ fst _ _ := SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    obtain hx | hx := mem_horn_or_mem_lastFace (p.app d x).2.2
    · exact (congrArg (q.app d) (hAr d x hx)).trans
        (congrArg (fun φ : (Eh : SSet.{u}) ⟶ S ↦ φ.app d ⟨x, hx⟩) hr)
    · exact (congrArg (q.app d) (hAg d x hx)).trans
        (congrArg (fun φ : (Ef : SSet.{u}) ⟶ S ↦ φ.app d ⟨x, hx⟩) hg)
  -- correct the end `0` by a homotopy relative to the boundary
  have hH' : H ≫ q = fst _ _ ≫ fst _ _ ≫ f := by
    rw [hH, ← hc₀, Category.assoc, hL, ι₀_fst_assoc]
  have hHr' : (Vb.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ Vb.ι ≫ ι₀ ≫ L := hHr
  obtain ⟨w, hw, hw₀, hwL⟩ :=
    hq.exists_change_end_zero Vb (fst X _ ≫ f) L H hL hH' hH₀ hHr'
  refine ⟨A, hA, ?_, w, hw, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ ↦ ?_
    have hx' : x ∈ Eh.obj d := by
      change s.app d x ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨0, fun h ↦ h.elim (fun ⟨l, hl⟩ ↦ ?_) (Fin.succ_ne_zero (Fin.last m)).symm⟩
      exact Fin.succ_ne_zero (Fin.last m) ((hx l).symm.trans hl)
    exact (hAr d x hx').trans (hra d x hx' hx)
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨v, τ⟩, hx⟩ ↦ ?_
    obtain h | h : τ ∈ (stdSimplex.face {0}).obj d ∨ (v, τ) ∈ T₁.obj d := by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id fun h ↦
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    · have e := eq_const_of_mem_face h
      subst e
      refine (congrArg (fun φ : V ⟶ Y ↦ φ.app d v) (hw₀.trans hH₁)).trans ?_
      exact (hAg d _ (hb₀ d ⟨v, rfl⟩)).symm
    · refine (hwL d (v, τ) h).trans ?_
      exact (hLb d (v, τ) h).trans (hAr d _ (hT₁h d ⟨⟨(v, τ), h⟩, rfl⟩)).symm

end InfinityCat.LeftStraighten
