/-
A rung slides through the passage of an extremal label, modulo the killed weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.BlockHom
import Canon.Lemmas.FoamCategories.Invariance.KilledExtremal
import Canon.Lemmas.FoamCategories.Invariance.SlideWord

/-!
# A rung slides through an extremal passage

Let `P`, `Q` be adjacent nodes and `λ` a weight with `ε ⟨h_Q, λ⟩ = b + r` and
`ε ⟨h_P, λ⟩ = a - b - r`, such that `E_{εQ}` leads to a killed weight at `λ` and at
`λ + r ε α_P`, and `E_{εP}^(r+1)` at `λ - b ε α_Q`.  In gl_m these are the labels `a`, `b + r`
next to a label `0` or `n`, which passes them.  The rung `E_{εQ}^(r)` after the passage,
conjugated by the passages before and after it, is then the rung `E_{εP}^(r) 1_λ`.

## Main results

* `FoamCat.isTriangular_killed_block`: the shifts of one divided power form a triangular family.
* `FoamCat.nonempty_killed_iso_slide`: the slide.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
  LaurentPolynomial Idempotents

universe u v w u' v'

namespace FoamCat

/-- An object made up of zero objects is zero. -/
theorem HasMultiplicity.id_eq_zero_of_forall {D : Type u'} [Category.{v'} D] [Preadditive D]
    {Y : ℤ → D} {X : D} {P : LaurentPolynomial ℤ} (h : HasMultiplicity Y X P)
    (hY : ∀ t, 𝟙 (Y t) = 0) : 𝟙 X = 0 := by
  obtain ⟨M, _, _, d, ⟨Δ⟩, -⟩ := h
  refine Δ.sum_proj_incl.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  rw [← Category.id_comp (Δ.incl j), hY, Limits.zero_comp, Limits.comp_zero]

section Generic

variable {K : Type w} [Field K] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear K (a ⟶ b)] [Grading B]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : K) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

/-- Under a full linear functor the shifts of the image of an idempotent with only scalar
endomorphisms and no morphisms to its higher shifts form a triangular family. -/
theorem isTriangular_idemObj {a b : B} {f : a ⟶ b} (p : f ⟶ f) (hp : p ≫ p = p)
    (hd : p ∈ Grading.deg f f 0) (σ : ℤ) {D : Type*} [Category D] [Preadditive D] [Linear K D]
    (G : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) ⥤ D) [G.Full] [G.Additive]
    (hG : letI := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b); G.Linear K)
    (hneg : ∀ s t : ℤ, s < t → ∀ φ : Shifted.idemObj f (σ + s) p hp hd ⟶
      Shifted.idemObj f (σ + t) p hp hd, φ = 0)
    (hscalar : ∀ (s : ℤ) (φ : Shifted.idemObj f (σ + s) p hp hd ⟶
      Shifted.idemObj f (σ + s) p hp hd),
      ∃ r : K, (φ.f PUnit.unit PUnit.unit).1 = r • p) :
    IsTriangular K fun s : ℤ => G.obj (Shifted.idemObj f (σ + s) p hp hd) := by
  let _ := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b)
  have := hG
  constructor
  · intro s t hst φ
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    rw [hneg s t hst g, Functor.map_zero]
  · intro s φ
    obtain ⟨g, rfl⟩ := G.map_surjective φ
    obtain ⟨r, hr⟩ := hscalar s g
    refine ⟨r, ?_⟩
    rw [show g = r • 𝟙 _ from Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => Subtype.ext hr),
      Functor.map_smul, CategoryTheory.Functor.map_id]

end Generic

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  (bad : Set X) (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
include hQsymm ht

/-- The shifts of one divided power form a triangular family modulo the killed weights. -/
theorem isTriangular_killed_block (e : ℤˣ) (i : I) (r : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i, r)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam mu
    IsTriangular k fun s : ℤ => (killedFunctor bad lam mu).obj
      (U.divPowObj k α h Q c C hα hQ0 hQ [(e, i, r)] lam mu hw s) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam mu
  exact isTriangular_idemObj (B := U k α h Q c)
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx)
    (U.divIdem k α h Q c [(e, i, r)] lam mu hw)
    (U.divIdem_comp_self k α h Q c hQ0 [(e, i, r)] lam mu hw)
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(e, i, r)] lam mu hw) (divShift C [(e, i, r)])
    (killedFunctor bad lam mu) (inferInstanceAs (Functor.Linear k (objectQuotientFunctor _)))
    (fun _ _ hst => hom_divPowObj_block_eq_zero hQsymm ht e i r lam mu hw hst)
    (fun s => exists_smul_id_block hQsymm ht e i r lam mu hw s)

omit hQsymm ht in
/-- The slide, for any functor that kills the words through the bad weights and sends the shifts
of the rung to a triangular family. -/
theorem nonempty_iso_slide {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    {lam mu : X}
    (G : letI := U.grading k α h Q c C hα hQ0 hQ
      Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (U.obj k α h Q c mu))) ⥤ D)
    [G.Additive] (F : ℤ → D ⥤ D) [∀ a, (F a).Additive]
    (hF : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (a s : ℤ) (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (p : f ⟶ f) (hp : p ≫ p = p)
        (hd : p ∈ Grading.deg f f 0),
        (F a).obj (G.obj (Shifted.idemObj f s p hp hd)) ≅
          G.obj (Shifted.idemObj f (a + s) p hp hd))
    (hkill : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (u v : List (Letter I)), wordAct (act α) v lam ∈ bad →
        ∀ (hu : wordAct (act α) (u ++ v) lam = mu) (s : ℤ),
          𝟙 ((idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
            (Shifted.mk (U.obj k α h Q c mu)) ⋙ G).obj (Shifted.Hom.mk
              (homMk (u ++ v) hu : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) s)) = 0)
    {e : ℤˣ} {i₁ i₂ : I} (hC : C.cartan i₁ i₂ = -1) (hC' : C.cartan i₂ i₁ = -1) {a b r : ℕ}
    (hh₂ : (e : ℤ) * h i₂ lam = (b : ℤ) + r) (hh₁ : (e : ℤ) * h i₁ lam = (a : ℤ) - b - r)
    (hb₂ : lam + (e : ℤ) • α i₂ ∈ bad)
    (hb₂' : lam + ((r : ℤ) * e) • α i₁ + (e : ℤ) • α i₂ ∈ bad)
    (hb₁ : lam - ((b : ℤ) * e) • α i₂ + (((r : ℤ) + 1) * e) • α i₁ ∈ bad)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i₁, r)] = mu)
    (tri : IsTriangular k fun s : ℤ =>
      G.obj (U.divPowObj k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw s))
    (hw' : lam + QuantumGroup.Udot.wtDiv α
      [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (G.obj (U.divPowObj k α h Q c C hα hQ0 hQ
        [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)] lam mu hw' 0) ≅
      G.obj (U.divPowObj k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw 0)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hne : i₁ ≠ i₂ := by
    rintro rfl
    rw [C.cartan_diag] at hC
    omega
  set w := [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)] with hwdef
  let G₀ := idKaroubi (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))
    (Shifted.mk (U.obj k α h Q c mu)) ⋙ G
  let Y : ℤ → D := fun s => G.obj (U.divPowObj k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw s)
  have eY : ∀ a s : ℤ, Nonempty ((F a).obj (Y s) ≅ Y (a + s)) := fun a s =>
    ⟨hF a _ _ _ (U.divIdem_comp_self k α h Q c hQ0 [(e, i₁, r)] lam mu hw)
      (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw) ≪≫
      eqToIso (congrArg (fun t => G.obj (Shifted.idemObj (U.word k α h Q c [(e, i₁, r)] lam mu hw)
        t (U.divIdem k α h Q c [(e, i₁, r)] lam mu hw)
        (U.divIdem_comp_self k α h Q c hQ0 [(e, i₁, r)] lam mu hw)
        (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw)))
        (add_left_comm a (divShift C [(e, i₁, r)]) s))⟩
  -- the weights
  have hee : (e : ℤ) * e = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hh₂' : (e : ℤ) * h i₂ (wordAct (act α) (List.replicate r (e, i₁)) lam) = b := by
    rw [wordAct_replicate, map_add, map_zsmul, hα, hC', smul_eq_mul, mul_add, hh₂]
    linear_combination (-(r : ℤ)) * hee
  have hh₁' : (e : ℤ) * h i₁ (wordAct (act α) (List.replicate b (-e, i₂)) lam) = (a : ℤ) - r := by
    rw [wordAct_replicate, map_add, map_zsmul, hα, hC, smul_eq_mul, mul_add, hh₁, Units.val_neg]
    linear_combination (b : ℤ) * hee
  have v₂ : wordAct (act α) [(e, i₂)] lam ∈ bad := by simpa [wordAct_cons, act] using hb₂
  have v₂' : wordAct (act α) ((e, i₂) :: List.replicate r (e, i₁)) lam ∈ bad := by
    rw [wordAct_cons, wordAct_replicate]
    simpa [act] using hb₂'
  have v₁ : wordAct (act α) (List.replicate (r + 1) (e, i₁) ++ List.replicate b (-e, i₂)) lam ∈
      bad := by
    rw [wordAct_append, wordAct_replicate, wordAct_replicate]
    convert hb₁ using 1
    rw [Units.val_neg]
    push_cast
    module
  have hbase : WordMultiplicityIn G₀ Y (List.replicate r (e, i₁))
      (qFactorial (colourVar C i₁) r) := by
    simpa [plainWord] using wordMultiplicityIn_plainWord (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) G [(e, i₁, r)] hw
  by_cases hz : 𝟙 (Y 0) = 0
  · -- the rung is killed, and so is the word
    have hY : ∀ t, 𝟙 (Y t) = 0 := fun t => by
      obtain ⟨φ⟩ := eY t 0
      have h1 := congrArg (F t).map hz
      rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
      have h2 : 𝟙 (Y (t + 0)) = 0 := by
        rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h1, Limits.zero_comp, Limits.comp_zero]
      rwa [add_zero] at h2
    have hplain : ∀ (hx : wordAct (act α) (plainWord w) lam = mu) (s : ℤ),
        𝟙 (G₀.obj (Shifted.Hom.mk
          (homMk (plainWord w) hx : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) s)) = 0 := by
      intro hx s
      refine id_eq_zero_of_forall_triangular (k := k) _ fun J _ Y' tri' h0 => ?_
      have zero : ∀ (u v : List (Letter I)), wordAct (act α) v lam ∈ bad →
          WordMultiplicityIn (G₀ ⋙ J) Y' (u ++ v) 0 := fun u v hv hu t => by
        rw [mul_zero]
        refine HasMultiplicity.of_id_eq_zero ?_
        rw [Functor.comp_obj, ← J.map_id, hkill u v hv hu t, Functor.map_zero]
      have := wordMultiplicity_slide (G₀ ⋙ J) a b r hne tri' h0 (fun u => zero u _ v₂)
        (fun u => zero u _ v₂') (fun u => zero u _ v₁) hh₂ hh₂' hh₁' (R := 0)
        (fun hu t => by
          rw [mul_zero, mul_zero]
          refine HasMultiplicity.of_id_eq_zero ?_
          rw [Functor.comp_obj, ← J.map_id, (hbase hu t).id_eq_zero_of_forall hY,
            Functor.map_zero]) hx s
      rw [mul_zero, mul_zero] at this
      exact this.id_eq_zero
    have hX : 𝟙 (G.obj (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw' 0)) = 0 := by
      obtain ⟨ι, _, _, d, ⟨j⟩, hsplit, -⟩ := exists_splitsInto_divIdem_list (C := C) (hα := hα)
        (hQ0 := hQ0) (hQ := hQ) (c := c) w lam mu hw'
      have hee' := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw'
      have hdd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw'
      obtain ⟨Δ⟩ := hsplit.nonempty_decomposition hee' hdd' (d j + (divShift C w + 0))
      let Xo : ℤ → D := fun t => G.obj (Shifted.idemObj (U.word k α h Q c w lam mu hw') t
        (U.divIdem k α h Q c w lam mu hw') hee' hdd')
      have h2 : 𝟙 (Xo (d j + (divShift C w + 0) - d j)) = 0 := by
        have h1 := (Δ.mapId G).incl_proj_self j (Finset.mem_univ _)
        refine h1.symm.trans ?_
        refine (congrArg ((Δ.mapId G).incl j ≫ ·) (Category.id_comp _).symm).trans ?_
        refine (congrArg (fun φ => (Δ.mapId G).incl j ≫ φ ≫ (Δ.mapId G).proj j)
          (hplain ((wordAct_plainWord α w lam).trans hw') _)).trans ?_
        exact (congrArg ((Δ.mapId G).incl j ≫ ·) Limits.zero_comp).trans Limits.comp_zero
      rw [add_sub_cancel_left] at h2
      exact h2
    exact ⟨⟨0, 0, Limits.zero_comp.trans hX.symm, Limits.zero_comp.trans hz.symm⟩⟩
  have h0 : ∀ t, 𝟙 (Y t) ≠ 0 := fun t ht' => hz (by
    obtain ⟨φ⟩ := eY (-t) t
    have h1 := congrArg (F (-t)).map ht'
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
    have h2 : 𝟙 (Y (-t + t)) = 0 := by
      rw [← φ.inv_hom_id, ← Category.id_comp φ.hom, h1, Limits.zero_comp, Limits.comp_zero]
    rwa [neg_add_cancel] at h2)
  refine nonempty_iso_of_wordMultiplicityIn G F hF tri (fun a s => (eY a s).some) w hw' ?_
  have zero : ∀ (u v : List (Letter I)), wordAct (act α) v lam ∈ bad →
      WordMultiplicityIn G₀ Y (u ++ v) 0 := fun u v hv hu t => by
    rw [mul_zero]
    exact HasMultiplicity.of_id_eq_zero (hkill u v hv hu t)
  have := wordMultiplicity_slide G₀ a b r hne tri h0 (fun u => zero u _ v₂)
    (fun u => zero u _ v₂') (fun u => zero u _ v₁) hh₂ hh₂' hh₁' (R := 1)
    (by rw [mul_one]; exact hbase)
  rw [mul_one] at this
  exact this

/-- **A rung slides through an extremal passage.** -/
theorem nonempty_killed_iso_slide {e : ℤˣ} {i₁ i₂ : I} (hC : C.cartan i₁ i₂ = -1)
    (hC' : C.cartan i₂ i₁ = -1) {a b r : ℕ} {lam mu : X}
    (hh₂ : (e : ℤ) * h i₂ lam = (b : ℤ) + r) (hh₁ : (e : ℤ) * h i₁ lam = (a : ℤ) - b - r)
    (hb₂ : lam + (e : ℤ) • α i₂ ∈ bad)
    (hb₂' : lam + ((r : ℤ) * e) • α i₁ + (e : ℤ) • α i₂ ∈ bad)
    (hb₁ : lam - ((b : ℤ) * e) • α i₂ + (((r : ℤ) + 1) * e) • α i₁ ∈ bad)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(e, i₁, r)] = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α
      [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)] = mu) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty ((killedFunctor bad lam mu).obj (U.divPowObj k α h Q c C hα hQ0 hQ
        [(e, i₂, b), (e, i₁, a + r), (e, i₂, r), (-e, i₁, a), (-e, i₂, b + r)] lam mu hw' 0) ≅
      (killedFunctor bad lam mu).obj
        (U.divPowObj k α h Q c C hα hQ0 hQ [(e, i₁, r)] lam mu hw 0)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam mu
  exact nonempty_iso_slide bad (killedFunctor bad lam mu)
    (fun a => killedShift (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ) bad lam mu a)
    (fun a s f p hp hd => eqToIso (congrArg (fun t => (killedFunctor bad lam mu).obj
      (Shifted.idemObj f t p hp hd)) (add_comm s a)))
    (fun u v hv _ s => id_objectQuotient_eq_zero ⟨_, s, ⟨u, v, rfl, hv⟩, rfl⟩)
    hC hC' hh₂ hh₁ hb₂ hb₂' hb₁ hw (isTriangular_killed_block bad hQsymm ht e i₁ r lam mu hw) hw'

end FoamCat
