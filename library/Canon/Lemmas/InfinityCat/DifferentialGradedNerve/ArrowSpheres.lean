import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowConstruction
import Canon.Lemmas.InfinityCat.UnderVertex.Spheres
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne

/-!
# Spheres and prisms of arrows out of an object of a differential graded nerve

A sphere of arrows out of `a` over a vertex `b` of a full simplicial subset of a differential
graded nerve has as value a cycle of degree `d` of the complex of morphisms from `a` to `b`, and
every cycle occurs.  It bounds if and only if the cycle is a boundary, and a prism with zero sides
over an edge makes the cycle at the end homologous to the edge composed with the cycle at the
start.

## Main results

* `InfinityCat.DGNerve.Simplex.d_sphereValue`, `InfinityCat.DGNerve.Simplex.exists_sphere`.
* `InfinityCat.DGNerve.Simplex.isNull_iff`.
* `InfinityCat.DGNerve.Simplex.exists_d_eq_of_isPrism`.
-/

universe t w v u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve.Simplex

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {d : ℕ}
  {P : Set ((dgNerve k C) _⦋0⦌)}

/-- The restrictions of an edge or a vertex have no values of positive degree. -/
theorem map_f_eq_zero_of_le_one {N M : ℕ} (x : Simplex k C N) (hN : N ≤ 1)
    (α : Fin (M + 1) →o Fin (N + 1)) (m : ℕ) (i j : Fin (M + 1)) (c : Fin (m + 1) → Fin (M + 1))
    (h : IsChain i j c) : (x.map α).f (m + 1) i j c h = 0 := by
  refine x.f_eq_zero m _ _ _ _ fun hs => ?_
  have h₁ : (α i : ℕ) < α (c 0) := hs.left_lt 0
  have h₂ : (α (c 0) : ℕ) < α j := hs.lt_right 0
  have := (α j).isLt
  omega

/-- A simplex at a map out of a simplex is the restriction of that of its classifying element. -/
theorem app_eq_map {X : SSet.{t}} {n m : ℕ} (f : Δ[n] ⟶ X) (s : Δ[n] _⦋m⦌) :
    f.app _ s = X.map (stdSimplex.objEquiv s).op (SSet.yonedaEquiv f) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [Equiv.apply_symm_apply]
  rfl

/-- A constant map as a simplex. -/
theorem yonedaEquiv_const_eq_map {X : SSet.{t}} {n : ℕ} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (const x : Δ[n] ⟶ X) = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x :=
  rfl

variable {a b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}

/-- The last vertex of a simplex with projection a restriction. -/
theorem obj_last_of_forget {N : ℕ} (y : (underVertex a) _⦋d⦌) (g : ⦋d⦌ ⟶ ⦋N⦌)
    (s : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋N⦌)
    (h : (underVertex.forget a).app _ y = (fullSubcomplex (dgNerve k C) P : SSet).map g.op s) :
    (under y.1).obj (Fin.last (d + 1)) = (under s).obj (g.toOrderHom (Fin.last d)) := by
  rw [← Fin.succ_last]
  exact congrArg (fun p => (under p).obj (Fin.last d)) h

/-- The projection of a simplex of a fibre. -/
theorem forget_yonedaEquiv {x : Δ[d] ⟶ underVertex a} (h : x ≫ underVertex.forget a = const b) :
    (underVertex.forget a).app _ (SSet.yonedaEquiv x) =
      (fullSubcomplex (dgNerve k C) P : SSet).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b := by
  rw [← SSet.yonedaEquiv_comp, h, yonedaEquiv_const_eq_map]

/-- The value of a simplex in the fibre over `b`, in the complex of morphisms from `a` to `b`. -/
def sphereValue (x : Δ[d] ⟶ underVertex a) (h : x ≫ underVertex.forget a = const b) :
    (hom (k := k) ((under a).obj 0) ((under b).obj 0)).X (d : ℤ) :=
  arrowValue a (SSet.yonedaEquiv x)
    ((obj_last_of_forget _ _ b (forget_yonedaEquiv h)).trans rfl)

/-- The value of an arrow that is a simplex in the fibre over `b`. -/
theorem arrowValue_eq_sphereValue {x : (underVertex a) _⦋d⦌} {y : Δ[d] ⟶ underVertex a}
    (e : y = SSet.yonedaEquiv.symm x) (h : y ≫ underVertex.forget a = const b)
    (hV : (under x.1).obj (Fin.last (d + 1)) = (under b).obj 0) :
    arrowValue a x hV = sphereValue y h := by
  subst e
  exact arrowValue_congr a (Equiv.apply_symm_apply _ _).symm _

/-- Zero over a vertex as a simplex. -/
theorem yonedaEquiv_zeroOn (b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌) :
    SSet.yonedaEquiv (zeroOn (underVertexSubtraction a) b : Δ[d] ⟶ underVertex a) =
      zeroArrow a ((fullSubcomplex (dgNerve k C) P : SSet).map
        (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b) := by
  rw [zeroOn, SSet.yonedaEquiv_comp, yonedaEquiv_const_eq_map]
  rfl

/-- The faces of a sphere are zero. -/
theorem δ_eq_zeroArrow {N : ℕ} {x : Δ[N + 1] ⟶ underVertex a}
    (h : IsSphere (underVertexSubtraction a) b x) (l : Fin (N + 2)) :
    (underVertex a).δ l (SSet.yonedaEquiv x) =
      zeroArrow a ((fullSubcomplex (dgNerve k C) P : SSet).map
        (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0).op b) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, h.2, zeroOn,
    ← Category.assoc, comp_const]
  exact yonedaEquiv_zeroOn b

/-- A predecessor degree, or a vanishing differential. -/
theorem d_eq_zero_or {U V : C} (n : ℕ) (p : ℤ) :
    (hom (k := k) U V).d (n : ℤ) p = 0 ∨ p = (n : ℤ) - 1 := by
  by_cases hp : p + 1 = (n : ℤ)
  · exact Or.inr (by omega)
  · exact Or.inl ((hom (k := k) U V).shape _ _ hp)

/-- A sign commutes with the differential. -/
theorem smul_d_smul {U V : C} {n p : ℤ} (ε : ℤˣ) (φ : ℤˣ) (w : (hom (k := k) U V).X n)
    (h : ε = φ := by rfl) :
    ε • ((hom (k := k) U V).d n p).hom (φ • w) = ((hom (k := k) U V).d n p).hom w := by
  subst h
  rw [Units.smul_def, Units.smul_def, map_zsmul, ← Units.smul_def, ← Units.smul_def, smul_smul,
    Int.units_mul_self, one_smul]

/-- A face omitting a vertex after the first, on the last vertex. -/
theorem cons_δ_last {N : ℕ} (t : Fin (N + 2)) :
    (underVertex.cons (SimplexCategory.δ t)).toOrderHom (Fin.last (N + 1)) =
      (t.succAbove (Fin.last N)).succ := by
  rw [underVertex.cons_δ, ← Fin.succ_last]
  exact Fin.succ_succAbove_succ t (Fin.last N)

/-- The value of a sphere is a cycle. -/
theorem d_sphereValue {x : Δ[d] ⟶ underVertex a} (h : IsSphere (underVertexSubtraction a) b x)
    (p : ℤ) :
    ((hom (k := k) ((under a).obj 0) ((under b).obj 0)).d (d : ℤ) p).hom (sphereValue x h.1) =
      0 := by
  rcases d_eq_zero_or (k := k) (U := (under a).obj 0) (V := (under b).obj 0) d p with e | rfl
  · rw [e]; rfl
  obtain _ | N := d
  · have key : ∀ {U V : C} (s : Simplex k C 1) (hU : s.obj 0 = U) (hV : s.obj 1 = V),
        ((hom (k := k) U V).d ((0 : ℕ) : ℤ) (-1)).hom (s.valueAt 0 hU hV (fullChain 0)) = 0 := by
      rintro U V s rfl rfl
      exact s.boundaryEq_rawValue (isStrictChain_fullChain 0).isChain
    exact key (under (SSet.yonedaEquiv x).1) (obj_zero a _)
      (obj_last_of_forget _ _ b (forget_yonedaEquiv h.1))
  rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]
  have hobj : ∀ l, (under ((underVertex a).δ l (SSet.yonedaEquiv x)).1).obj (Fin.last (N + 1)) =
      (under b).obj 0 := fun l => by
    rw [δ_eq_zeroArrow h l]
    rfl
  have hhigh : ∀ m i j c hc,
      (under ((underVertex.forget a).app _ (SSet.yonedaEquiv x))).f (m + 1) i j c hc = 0 := by
    rw [forget_yonedaEquiv h.1]
    exact map_f_eq_zero_of_le_one (under b) zero_le_one _
  have hW : (under (SSet.yonedaEquiv x).1).obj (fullChain (N + 1) (Fin.last N)) =
      (under b).obj 0 :=
    congrArg (fun p : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋N + 1⦌ =>
      (under p).obj (Fin.last N).castSucc) (forget_yonedaEquiv h.1)
  have hzero : ∀ l, arrowValue a ((underVertex a).δ l (SSet.yonedaEquiv x)) (hobj l) = 0 :=
    fun l => (arrowValue_congr a (δ_eq_zeroArrow h l) _).trans (arrowValue_zeroArrow a _ _)
  refine (d_arrowValue a (SSet.yonedaEquiv x) hhigh _ hW (hobj _) fun t => hobj _).trans ?_
  rw [hzero, map_zero, add_zero]
  exact Finset.sum_eq_zero fun t _ => by rw [hzero, smul_zero]

/-- Every cycle is the value of a sphere. -/
theorem exists_sphere (z : (hom (k := k) ((under a).obj 0) ((under b).obj 0)).X (d : ℤ))
    (hz : ∀ p : ℤ,
      ((hom (k := k) ((under a).obj 0) ((under b).obj 0)).d (d : ℤ) p).hom z = 0) :
    ∃ (x : Δ[d] ⟶ underVertex a) (h : IsSphere (underVertexSubtraction a) b x),
      sphereValue x h.1 = z := by
  obtain ⟨x, hV, hx, hxv, hxf⟩ := exists_arrow_cycle a
    ((fullSubcomplex (dgNerve k C) P : SSet).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b) z hz
  have h₁ : SSet.yonedaEquiv.symm x ≫ underVertex.forget a = const b :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const_eq_map, hx])
  have h₂ : IsSphere (underVertexSubtraction a) b (SSet.yonedaEquiv.symm x) := by
    refine ⟨h₁, ?_⟩
    obtain _ | N := d
    · exact boundary.hom_ext₀
    refine boundary.hom_ext fun l => SSet.yonedaEquiv.injective ?_
    rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, zeroOn,
      ← Category.assoc, comp_const]
    refine (hxf (SimplexCategory.δ l) ⟨l, Fin.succAbove_ne l⟩).trans ?_
    rw [← Functor.map_comp_apply]
    exact (yonedaEquiv_zeroOn b).symm
  exact ⟨_, h₂, (arrowValue_congr a (SSet.yonedaEquiv.apply_symm_apply x) _).trans hxv⟩

/-- A sphere bounds if and only if its value is a boundary. -/
theorem isNull_iff {x : Δ[d] ⟶ underVertex a} (h : IsSphere (underVertexSubtraction a) b x) :
    IsNull (underVertexSubtraction a) b x ↔
      ∃ w : (hom (k := k) ((under a).obj 0) ((under b).obj 0)).X ((d + 1 : ℕ) : ℤ),
        ((hom (k := k) ((under a).obj 0) ((under b).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w =
          sphereValue x h.1 := by
  constructor
  · rintro ⟨R, hR, hR₀, hRl⟩
    have hface : ∀ l : Fin (d + 1), (underVertex a).δ l.succ (SSet.yonedaEquiv R) =
        zeroArrow a ((fullSubcomplex (dgNerve k C) P : SSet).map
          (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op b) := fun l => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hRl]
      exact yonedaEquiv_zeroOn b
    have hface₀ : (underVertex a).δ 0 (SSet.yonedaEquiv R) = SSet.yonedaEquiv x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hR₀]
    have hobj : ∀ l, (under ((underVertex a).δ l (SSet.yonedaEquiv R)).1).obj (Fin.last (d + 1)) =
        (under b).obj 0 := by
      refine Fin.cases ?_ fun l => ?_
      · rw [hface₀]; exact obj_last_of_forget _ _ b (forget_yonedaEquiv h.1)
      · rw [hface]; rfl
    have hhigh : ∀ m i j c hc,
        (under ((underVertex.forget a).app _ (SSet.yonedaEquiv R))).f (m + 1) i j c hc = 0 := by
      rw [forget_yonedaEquiv hR]
      exact map_f_eq_zero_of_le_one (under b) zero_le_one _
    have hV : (under (SSet.yonedaEquiv R).1).obj (Fin.last (d + 2)) = (under b).obj 0 :=
      obj_last_of_forget _ _ b (forget_yonedaEquiv hR)
    have hW : (under (SSet.yonedaEquiv R).1).obj (fullChain (d + 1) (Fin.last d)) =
        (under b).obj 0 :=
      congrArg (fun p : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋d + 1⦌ =>
        (under p).obj (Fin.last d).castSucc) (forget_yonedaEquiv hR)
    have hzero : ∀ l : Fin (d + 1),
        arrowValue a ((underVertex a).δ l.succ (SSet.yonedaEquiv R)) (hobj l.succ) = 0 := fun l =>
      (arrowValue_congr a (hface l) _).trans (arrowValue_zeroArrow a _ _)
    refine ⟨((d + 1 : ℕ) : ℤ).negOnePow • arrowValue a (SSet.yonedaEquiv R) hV, ?_⟩
    rw [Units.smul_def, map_zsmul,
      d_arrowValue a (SSet.yonedaEquiv R) hhigh hV hW (hobj _) fun t => hobj _]
    have hlast : arrowValue a ((underVertex a).δ (Fin.last (d + 1)) (SSet.yonedaEquiv R))
        (hobj _) = 0 := by
      simpa only [Fin.succ_last] using hzero (Fin.last d)
    rw [hlast, map_zero, add_zero, Finset.sum_eq_single (0 : Fin (d + 1))]
    · rw [Fin.val_zero, Nat.sub_zero, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
      exact (arrowValue_congr a (show (underVertex a).δ (0 : Fin (d + 1)).castSucc _ = _ from
        hface₀) _).trans rfl
    · intro t _ ht
      obtain ⟨s, rfl⟩ := t.eq_succ_of_ne_zero ht
      refine (congrArg _ ?_).trans (smul_zero _)
      exact (arrowValue_congr a (show (underVertex a).δ s.succ.castSucc _ = zeroArrow a _ by
        rw [← Fin.succ_castSucc]; exact hface s.castSucc) _).trans (arrowValue_zeroArrow a _ _)
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rintro ⟨w, hw⟩
    obtain ⟨R, hV, hR, hRl, hRv⟩ := exists_arrow_boundary a
      ((fullSubcomplex (dgNerve k C) P : SSet).map (SimplexCategory.const ⦋d + 1⦌ ⦋0⦌ 0).op b)
      (((d + 1 : ℕ) : ℤ).negOnePow • w)
    have hconst : ∀ {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌), (fullSubcomplex (dgNerve k C) P : SSet).map g.op
        ((fullSubcomplex (dgNerve k C) P : SSet).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b) =
        (fullSubcomplex (dgNerve k C) P : SSet).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op b :=
      fun g => by rw [← Functor.map_comp_apply]; rfl
    have hπ₀ : (underVertex.forget a).app _ ((underVertex a).δ 0 R) =
        (underVertex.forget a).app _ (SSet.yonedaEquiv x) := by
      rw [forget_yonedaEquiv h.1, δ_naturality_apply, hR]
      exact hconst _
    refine ⟨SSet.yonedaEquiv.symm R, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const_eq_map, hR]), ?_,
      fun l => SSet.yonedaEquiv.injective ?_⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      refine arrow_ext a hπ₀ (fun {N} e l => ?_) hV ?_
      · subst e
        simp only [eqToHom_refl, Category.comp_id]
        show (underVertex a).δ l ((underVertex a).δ 0 R) = (underVertex a).δ l _
        rw [δ_eq_zeroArrow h l]
        refine (δ_comp_δ_apply (S := underVertex a) (Fin.zero_le l) R).symm.trans ?_
        rw [hRl, ← hconst (SimplexCategory.δ (0 : Fin (N + 2)))]
        exact (ConcreteCategory.congr_hom
          ((zeroSection a).naturality (SimplexCategory.δ (0 : Fin (N + 2))).op) _).symm.trans
            (congrArg (zeroArrow a) (by rw [← hconst (SimplexCategory.δ l.succ)]; rfl))
      · exact (hRv.trans ((smul_d_smul _ _ w).trans hw))
    · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hRl]
      refine Eq.trans ?_ (yonedaEquiv_zeroOn b).symm
      exact congrArg (zeroArrow a) (hconst _)

/-- The value of an edge, between given vertices. -/
def edgeValue (f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})) {U V : C}
    (hU : (under (SSet.yonedaEquiv f)).obj 0 = U) (hV : (under (SSet.yonedaEquiv f)).obj 1 = V) :
    (hom (k := k) U V).X ((0 : ℕ) : ℤ) :=
  (under (SSet.yonedaEquiv f)).valueAt 0 hU hV Fin.elim0

/-- The time coordinate of a vertex of a prism simplex. -/
theorem objEquiv_objMk₁ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (stdSimplex.objEquiv (stdSimplex.objMk₁.{t} i)).toOrderHom j =
      if j.castSucc < i then 0 else 1 :=
  rfl

/-- The first coordinate of a prism simplex omits a vertex when a face omits neither end of its
step. -/
theorem not_surjective_δ_σ {p : Fin (d + 1)} {t : Fin (d + 2)} (h₁ : t ≠ p.castSucc)
    (h₂ : t ≠ p.succ) :
    ¬ Function.Surjective (SimplexCategory.δ t ≫ SimplexCategory.σ p).toOrderHom := by
  intro hs
  obtain ⟨r, hr⟩ := hs (p.predAbove t)
  change p.predAbove (t.succAbove r) = p.predAbove t at hr
  have hne := Fin.succAbove_ne t r
  revert hr hne
  generalize t.succAbove r = s
  intro hr hne
  have h₁' : (t : ℕ) ≠ p := fun e => h₁ (Fin.ext (by simpa using e))
  have h₂' : (t : ℕ) ≠ p + 1 := fun e => h₂ (Fin.ext (by simpa using e))
  have hne' : (s : ℕ) ≠ t := fun e => hne (Fin.ext e)
  have e := congrArg Fin.val hr
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc] at e
  split_ifs at e <;> simp only [Fin.val_pred, Fin.coe_castPred] at e <;> omega

/-- Prisms with zero sides carry the value of the start to that of the end. -/
theorem exists_d_eq_of_isPrism {f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}
    {b₀ b₁ : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}
    (hb₀ : (under (SSet.yonedaEquiv f)).obj 0 = (under b₀).obj 0)
    (hb₁ : (under (SSet.yonedaEquiv f)).obj 1 = (under b₁).obj 0)
    {Φ : Δ[d] ⊗ Δ[1] ⟶ underVertex a} (hΦ : IsPrism (underVertexSubtraction a) f Φ)
    (h₀ : (ι₀ ≫ Φ) ≫ underVertex.forget a = const b₀)
    (h₁ : (ι₁ ≫ Φ) ≫ underVertex.forget a = const b₁) :
    ∃ w : (hom (k := k) ((under a).obj 0) ((under b₁).obj 0)).X ((d + 1 : ℕ) : ℤ),
      ((hom (k := k) ((under a).obj 0) ((under b₁).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w =
        sphereValue (ι₁ ≫ Φ) h₁ - comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
          (edgeValue f hb₀ hb₁) (sphereValue (ι₀ ≫ Φ) h₀) := by
  -- the simplices of the prism and their common faces
  let R : Fin (d + 1) → (underVertex a) _⦋d + 1⦌ := fun p =>
    Φ.app _ (stdSimplex.objEquiv.symm (SimplexCategory.σ p), stdSimplex.objMk₁ p.succ.castSucc)
  let Y : Fin (d + 2) → (underVertex a) _⦋d⦌ := fun q =>
    Φ.app _ (stdSimplex.objEquiv.symm (𝟙 _), stdSimplex.objMk₁ q)
  have hfst : ∀ (p : Fin (d + 1)) (t : Fin (d + 2)),
      (Δ[d] : SSet.{max u v}).δ t (stdSimplex.objEquiv.symm (SimplexCategory.σ p)) =
        stdSimplex.objEquiv.symm (SimplexCategory.δ t ≫ SimplexCategory.σ p) := fun p t => rfl
  have hδ : ∀ p : Fin (d + 1), (underVertex a).δ p.castSucc (R p) = Y p.castSucc ∧
      (underVertex a).δ p.succ (R p) = Y p.succ := fun p => by
    constructor
    · refine (δ_naturality_apply Φ _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
      · refine (hfst p _).trans ?_
        rw [SimplexCategory.δ_comp_σ_self]
      · refine (stdSimplex.δ_objMk₁_of_lt _ _ ?_).trans ?_
        · rw [Fin.castSucc_lt_castSucc_iff]; exact Fin.castSucc_lt_succ
        · exact congrArg _ (Fin.ext (by simp))
    · refine (δ_naturality_apply Φ _ _).symm.trans (congrArg _ (Prod.ext ?_ ?_))
      · refine (hfst p _).trans ?_
        rw [SimplexCategory.δ_comp_σ_succ]
      · refine (stdSimplex.δ_objMk₁_of_le _ _ le_rfl).trans ?_
        rw [Fin.castPred_castSucc]
  have hzero : ∀ (p : Fin (d + 1)) (t : Fin (d + 2)), t ≠ p.castSucc → t ≠ p.succ →
      ∃ τ, (underVertex a).δ t (R p) = zeroArrow a τ := fun p t ht₁ ht₂ => by
    let e : ((∂Δ[d] : SSet.{max u v}) ⊗ Δ[1]) _⦋d⦌ :=
      (⟨stdSimplex.objEquiv.symm (SimplexCategory.δ t ≫ SimplexCategory.σ p),
        not_surjective_δ_σ ht₁ ht₂⟩, (Δ[1] : SSet.{max u v}).δ t (stdSimplex.objMk₁ p.succ.castSucc))
    refine ⟨(snd _ _ ≫ f).app _ e, ?_⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.2 _) e)
    exact (δ_naturality_apply Φ _ _).symm.trans (congrArg _ (Prod.ext (hfst p t) rfl))
  -- their projections
  have hR : ∀ p, (underVertex.forget a).app _ (R p) = (fullSubcomplex (dgNerve k C) P : SSet).map
      (stdSimplex.objEquiv (stdSimplex.objMk₁.{max u v} p.succ.castSucc)).op
        (SSet.yonedaEquiv f) := fun p =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.1 _) _).trans (app_eq_map f _)
  have hY : ∀ q, (underVertex.forget a).app _ (Y q) = (fullSubcomplex (dgNerve k C) P : SSet).map
      (stdSimplex.objEquiv (stdSimplex.objMk₁.{max u v} q)).op (SSet.yonedaEquiv f) := fun q =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ.1 _) _).trans (app_eq_map f _)
  have hYlast : ∀ q : Fin (d + 1),
      (under (Y q.castSucc).1).obj (Fin.last (d + 1)) = (under b₁).obj 0 := fun q => by
    refine (obj_last_of_forget _ _ _ (hY q.castSucc)).trans ?_
    rw [objEquiv_objMk₁, if_neg (not_lt.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last q)))]
    exact hb₁
  have hYend : (under (Y (Fin.last (d + 1))).1).obj (Fin.last (d + 1)) = (under b₀).obj 0 := by
    refine (obj_last_of_forget _ _ _ (hY _)).trans ?_
    rw [objEquiv_objMk₁, if_pos (Fin.castSucc_lt_last _)]
    exact hb₀
  have hlast : ∀ p : Fin (d + 1), (under (R p).1).obj (Fin.last (d + 2)) = (under b₁).obj 0 :=
    fun p => by
      refine (obj_last_of_forget _ _ _ (hR p)).trans ?_
      rw [objEquiv_objMk₁, if_neg (not_lt.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)))]
      exact hb₁
  let G : Fin (d + 2) → (hom (k := k) ((under a).obj 0) ((under b₁).obj 0)).X (d : ℤ) :=
    Fin.lastCases (comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (edgeValue f hb₀ hb₁)
      (arrowValue a (Y (Fin.last (d + 1))) hYend)) fun q => arrowValue a (Y q.castSucc) (hYlast q)
  have hstep : ∀ p : Fin (d + 1), ((d + 1 - p : ℕ) : ℤ).negOnePow •
      ((hom (k := k) ((under a).obj 0) ((under b₁).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom
        (arrowValue a (R p) (hlast p)) = G p.castSucc - G p.succ := by
    intro p
    let W : C := (under (R p).1).obj (fullChain (d + 1) (Fin.last d))
    have hW : (under (R p).1).obj (fullChain (d + 1) (Fin.last d)) = W := rfl
    have hVl : (under ((underVertex a).δ (Fin.last (d + 1)) (R p)).1).obj (Fin.last (d + 1)) =
        W := by
      exact congrArg (under (R p).1).obj ((cons_δ_last _).trans (by simp [fullChain]))
    have hVt : ∀ t : Fin (d + 1), (under ((underVertex a).δ t.castSucc (R p)).1).obj
        (Fin.last (d + 1)) = (under b₁).obj 0 := fun t => by
      refine Eq.trans ?_ (hlast p)
      exact congrArg (under (R p).1).obj ((cons_δ_last _).trans (by simp))
    have hhigh : ∀ m i j c hc,
        (under ((underVertex.forget a).app _ (R p))).f (m + 1) i j c hc = 0 := by
      rw [hR]
      exact map_f_eq_zero_of_le_one (under (SSet.yonedaEquiv f)) le_rfl _
    rw [d_arrowValue a (R p) hhigh (hlast p) hW hVl hVt]
    have hoff : ∀ t : Fin (d + 1), t.castSucc ≠ p.castSucc → t.castSucc ≠ p.succ →
        arrowValue a ((underVertex a).δ t.castSucc (R p)) (hVt t) = 0 := fun t h h' => by
      obtain ⟨τ, hτ⟩ := hzero p _ h h'
      exact (arrowValue_congr a hτ _).trans (arrowValue_zeroArrow a _ _)
    have hmid : arrowValue a ((underVertex a).δ p.castSucc (R p)) (hVt p) = G p.castSucc :=
      (arrowValue_congr a (hδ p).1 _).trans (by simp only [G, Fin.lastCases_castSucc])
    rcases p.eq_castSucc_or_eq_last with ⟨q, rfl⟩ | rfl
    · -- an inner step
      have hcut : arrowValue a ((underVertex a).δ (Fin.last (d + 1)) (R q.castSucc)) hVl = 0 := by
        obtain ⟨τ, hτ⟩ := hzero q.castSucc (Fin.last (d + 1))
          (Fin.castSucc_lt_last _).ne' (by simp [Fin.ext_iff]; omega)
        exact (arrowValue_congr a hτ _).trans (arrowValue_zeroArrow a _ _)
      have hne : q.castSucc ≠ q.succ := (Fin.castSucc_lt_succ (i := q)).ne
      rw [hcut, map_zero, add_zero, ← Finset.sum_subset
        (Finset.subset_univ {q.castSucc, q.succ}) (fun t _ ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
          rw [hoff t (fun e => ht.1 (Fin.castSucc_injective _ e)) (fun e => ht.2 (by
            rw [← Fin.castSucc_inj, e, Fin.succ_castSucc])), smul_zero]),
        Finset.sum_pair hne, hmid]
      have hnext : arrowValue a ((underVertex a).δ q.succ.castSucc (R q.castSucc)) (hVt q.succ) =
          G q.castSucc.succ := by
        refine (arrowValue_congr a (show (underVertex a).δ q.succ.castSucc (R q.castSucc) =
          Y q.succ.castSucc by rw [← Fin.succ_castSucc]; exact (hδ q.castSucc).2) _).trans ?_
        rw [congrArg G (Fin.succ_castSucc q)]
        simp only [G, Fin.lastCases_castSucc]
      have hsign : ((d + 1 - (q.succ : ℕ) : ℕ) : ℤ).negOnePow =
          -((d + 1 - (q.castSucc : ℕ) : ℕ) : ℤ).negOnePow := by
        rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
        have := q.isLt
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact ⟨-1, by omega⟩
      rw [hnext, hsign, Units.neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul,
        Int.units_mul_self, one_smul]
    · -- the last step
      rw [Finset.sum_eq_single (Fin.last d) (fun t _ ht => by
          rw [hoff t (fun e => ht (Fin.castSucc_injective _ e))
            (by rw [Fin.succ_last]; exact (Fin.castSucc_lt_last t).ne), smul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hmid,
        show ((d + 1 - (Fin.last d : ℕ) : ℕ) : ℤ) = 1 by simp, Int.negOnePow_one]
      have hWb : W = (under b₀).obj 0 := by
        refine (congrArg (fun p : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋d + 1⦌ =>
          (under p).obj (Fin.last d).castSucc) (hR (Fin.last d))).trans ?_
        exact (congrArg (under (SSet.yonedaEquiv f)).obj
          ((objEquiv_objMk₁ _ _).trans (if_pos (by simp [Fin.lt_def])))).trans hb₀
      have hcomp : comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
          ((under (R (Fin.last d)).1).valueAt 0 hW (hlast (Fin.last d)) Fin.elim0)
          (arrowValue a ((underVertex a).δ (Fin.last (d + 1)) (R (Fin.last d))) hVl) =
            G (Fin.last d).succ := by
        have hedge : (under (R (Fin.last d)).1).valueAt 0 (hW.trans hWb) (hlast (Fin.last d))
            Fin.elim0 = edgeValue f hb₀ hb₁ := by
          have e₁ : HEq ((under (R (Fin.last d)).1).rawValue 0 (fullChain (d + 1) (Fin.last d))
              (Fin.last (d + 2)) Fin.elim0)
              ((under ((underVertex.forget a).app _ (R (Fin.last d)))).rawValue 0
                (Fin.last d).castSucc (Fin.last (d + 1)) Fin.elim0) := by
            refine (rawValue_heq rfl rfl rfl (Fin.succ_last _).symm (Fin.elim0 ·)).trans
              (heq_of_eq (rawValue_map (under (R (Fin.last d)).1)
                (underVertex.tailFace ⦋d + 1⦌).toOrderHom (i := (Fin.last d).castSucc)
                (j := Fin.last (d + 1)) (c := Fin.elim0) ⟨Fin.le_last _, fun a => a.elim0,
                  fun a => a.elim0, fun a => a.elim0⟩).symm)
          refine eq_of_heq ((valueAt_heq _ _ _ _).trans (e₁.trans ?_))
          rw [hR]
          refine (heq_of_eq (rawValue_map (under (SSet.yonedaEquiv f)) _ ⟨Fin.le_last _,
            fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩)).trans ?_
          refine (rawValue_heq rfl rfl ?_ ?_ (Fin.elim0 ·)).trans (valueAt_heq _ _ _ _).symm
          · exact (objEquiv_objMk₁ _ _).trans (if_pos (by simp [Fin.lt_def]))
          · exact (objEquiv_objMk₁ _ _).trans (if_neg (by simp))
        rw [show G (Fin.last d).succ = comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
          (edgeValue f hb₀ hb₁) (arrowValue a (Y (Fin.last (d + 1))) hYend) by
            rw [Fin.succ_last]; exact Fin.lastCases_last, ← hedge]
        clear hedge hoff hmid
        have hy : (underVertex a).δ (Fin.last (d + 1)) (R (Fin.last d)) = Y (Fin.last (d + 1)) := by
          simpa only [Fin.succ_last] using (hδ (Fin.last d)).2
        clear_value W
        subst hWb
        exact congrArg _ (arrowValue_congr a hy _)
      rw [hcomp, Units.neg_smul, one_smul, Units.neg_smul, one_smul, neg_add, neg_neg,
        ← sub_eq_add_neg]
  refine ⟨∑ p : Fin (d + 1), ((d + 1 - p : ℕ) : ℤ).negOnePow • arrowValue a (R p) (hlast p), ?_⟩
  simp only [map_sum, Units.smul_def, map_zsmul]
  simp only [← Units.smul_def, hstep, Finset.sum_sub_distrib]
  rw [eq_sub_iff_add_eq.2 (Fin.sum_univ_castSucc G).symm,
    eq_sub_iff_add_eq.2 ((add_comm _ _).trans (Fin.sum_univ_succ G).symm), sub_sub_sub_cancel_left]
  have htop : ι₁ ≫ Φ = SSet.yonedaEquiv.symm (Y 0) := SSet.yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply]
    exact congrArg (Φ.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
      ext i : 3
      rw [objEquiv_objMk₁, if_neg (not_lt.2 (Fin.zero_le _))]
      rfl))))
  have hbot : ι₀ ≫ Φ = SSet.yonedaEquiv.symm (Y (Fin.last (d + 1))) :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact congrArg (Φ.app _) (Prod.ext rfl (stdSimplex.objEquiv.injective (by
        ext i : 3
        rw [objEquiv_objMk₁, if_pos (Fin.castSucc_lt_last _)]
        rfl))))
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl]
    exact (Fin.lastCases_castSucc _).trans (arrowValue_eq_sphereValue htop _ _)
  · exact Fin.lastCases_last.trans (congrArg _ (arrowValue_eq_sphereValue hbot _ _))

/-- The value of a difference of simplices in a fibre. -/
theorem sphereValue_subHom {x y : Δ[d] ⟶ underVertex a}
    (hx : x ≫ underVertex.forget a = const b) (hy : y ≫ underVertex.forget a = const b)
    (e : x ≫ underVertex.forget a = y ≫ underVertex.forget a) :
    sphereValue ((underVertexSubtraction a).subHom x y e)
        ((SubtractionOver.subHom_comp _ x y e).trans hx) =
      sphereValue x hx - sphereValue y hy :=
  arrowValue_subArrow a (SSet.yonedaEquiv x) (SSet.yonedaEquiv y)
    ((forget_yonedaEquiv hx).trans (forget_yonedaEquiv hy).symm) _

/-- The value of zero over a vertex. -/
theorem sphereValue_zeroOn :
    sphereValue (zeroOn (underVertexSubtraction a) b : Δ[d] ⟶ underVertex a)
      ((underVertexSubtraction a).zero_over _) = 0 :=
  (arrowValue_congr a (yonedaEquiv_zeroOn b) _).trans (arrowValue_zeroArrow a _ _)

end InfinityCat.DGNerve.Simplex
