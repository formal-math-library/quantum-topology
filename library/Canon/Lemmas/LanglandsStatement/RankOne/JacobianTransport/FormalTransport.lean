import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Transport
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalSection
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAssociative

/-!
# The transport of a formal section

A formal section of a torsor on `A × V` with an addition moves the point `p` over `(a, v)` to
`p + s(a⁻¹ a', v)` over `(a', v)`, for `a'` close to `a`. This is a transport along the points of
`A × V` that are close in `A` and equal in `V`; it commutes with the action and with the addition.

## Main definitions

* `AlgebraicGeometry.IsCloseFst`: points of a product close in the first and equal in the second
  factor.
* `AlgebraicGeometry.SchemeTorsor.Addition.FormalSection.transport`: the transport.

## Main results

* `AlgebraicGeometry.SchemeTorsor.Addition.FormalSection.transport_act`: equivariance.
* `AlgebraicGeometry.SchemeTorsor.Addition.FormalSection.transport_add`: additivity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))}

/-- Points of a product that are close in the first factor and equal in the second. -/
def IsCloseFst (T : Type u) [CommRing T] [Algebra k T]
    (a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) : Prop :=
  IsClose (a ≫ fst A V) (b ≫ fst A V) ∧ a ≫ snd A V = b ≫ snd A V

namespace IsCloseFst

variable {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
  {a b c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V}

/-- Every point is related to itself. -/
theorem refl (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) : IsCloseFst T a a :=
  ⟨.refl _, rfl⟩

/-- The relation is symmetric. -/
theorem symm (h : IsCloseFst T a b) : IsCloseFst T b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- The relation is transitive. -/
theorem trans (h : IsCloseFst T a b) (h' : IsCloseFst T b c) : IsCloseFst T a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The relation is functorial in the algebra of values. -/
theorem comp (h : IsCloseFst T a b) (φ : T →ₐ[k] T') :
    IsCloseFst T' (algHomEquivSpec φ ≫ a) (algHomEquivSpec φ ≫ b) :=
  ⟨by simpa only [Category.assoc] using h.1.comp φ, by simp only [Category.assoc, h.2]⟩

end IsCloseFst

namespace SchemeTorsor.Addition.FormalSection

variable [GrpObj A]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

variable {T : Type u} [CommRing T] [Algebra k T]

/-- The displacement between two related points is close to `1`. -/
theorem isClose_displacement {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V}
    (h : IsCloseFst T a b) : IsClose ((a ≫ fst A V)⁻¹ * (b ≫ fst A V)) 1 := by
  simpa only [inv_mul_cancel] using (IsClose.refl (a ≫ fst A V)⁻¹).mul h.1.symm

/-- The section over the displacement lies over the parameter. -/
theorem map_proj_snd (t : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A) (v) (h : IsClose t 1) :
    S.map t v h ≫ E.proj ≫ snd A V = v := by
  rw [← Category.assoc, S.map_proj, lift_snd]

/-- Sections over equal pairs are equal. -/
theorem map_congr {t t' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A} {v v'} (ht : t = t')
    (hv : v = v') (h) (h') : S.map t v h = S.map t' v' h' := by
  subst ht hv
  rfl

/-- The point over the related point `b` obtained from `p`: `p` plus the section over the
displacement. -/
def transportPoint (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot :=
  Φ.add p (S.map _ (b ≫ snd A V) (isClose_displacement h))
    (by rw [S.map_proj_snd, ← Category.assoc, h.2])

/-- It lies over `b`. -/
theorem transportPoint_proj (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b) :
    S.transportPoint p b h ≫ E.proj = b := by
  rw [transportPoint, Φ.add_proj, ← Category.assoc (S.map _ _ _), S.map_proj, lift_fst,
    ← Category.assoc p, ← Category.assoc p, h.2, mul_inv_cancel_left, lift_comp_fst_snd]

/-- The point over `b` depends only on `p` and `b`. -/
theorem transportPoint_congr {p p' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot}
    {b b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V} (hp : p = p') (hb : b = b') (h) (h') :
    S.transportPoint p b h = S.transportPoint p' b' h' := by
  subst hp hb
  rfl

/-- It is natural in the algebra of values. -/
theorem comp_transportPoint {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b) (h') :
    algHomEquivSpec φ ≫ S.transportPoint p b h =
      S.transportPoint (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ b) h' := by
  rw [transportPoint, transportPoint, Φ.comp_add]
  refine Φ.add_congr rfl ((S.comp_map φ _ _ _).trans (S.map_congr ?_ ?_ _ _)) _ _
  · rw [MonObj.comp_mul, GrpObj.comp_inv]
    simp only [Category.assoc]
  · rw [Category.assoc]

variable [IsCommMonObj A] [IsAlgClosed k] [IsAbelianVariety A]

include he₀ in
/-- Over the same point nothing moves. -/
theorem transportPoint_self (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (h : IsCloseFst T (p ≫ E.proj) (p ≫ E.proj)) : S.transportPoint p (p ≫ E.proj) h = p := by
  have hz : ((p ≫ E.proj ≫ snd A V) ≫ e₀) ≫ E.proj ≫ snd A V = p ≫ E.proj ≫ snd A V := by
    simp [reassoc_of% he₀]
  have hs : S.map (((p ≫ E.proj) ≫ fst A V)⁻¹ * ((p ≫ E.proj) ≫ fst A V))
      ((p ≫ E.proj) ≫ snd A V) (isClose_displacement h) = (p ≫ E.proj ≫ snd A V) ≫ e₀ := by
    rw [S.map_congr (inv_mul_cancel _) (Category.assoc _ _ _) _ (IsClose.refl _), S.map_one]
  rw [transportPoint, Φ.add_congr rfl hs _ hz.symm]
  exact (Φ.comm he₀ _ p hz.symm).trans (Φ.zero_add he₀ p hz)

include he₀ in
/-- The transport is transitive. -/
theorem transportPoint_trans (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b)
    (h' : IsCloseFst T (S.transportPoint p b h ≫ E.proj) b')
    (h'' : IsCloseFst T (p ≫ E.proj) b') :
    S.transportPoint (S.transportPoint p b h) b' h' = S.transportPoint p b' h'' := by
  have hb : S.transportPoint p b h ≫ E.proj = b := S.transportPoint_proj p b h
  have hbb : IsCloseFst T b b' := h.symm.trans h''
  let t := ((p ≫ E.proj) ≫ fst A V)⁻¹ * (b ≫ fst A V)
  let t' := (b ≫ fst A V)⁻¹ * (b' ≫ fst A V)
  let w := b' ≫ snd A V
  have ht : IsClose t 1 := isClose_displacement h
  have ht' : IsClose t' 1 := isClose_displacement hbb
  have hps : p ≫ E.proj ≫ snd A V = S.map t w ht ≫ E.proj ≫ snd A V := by
    rw [S.map_proj_snd, ← Category.assoc]
    exact h''.2
  have hss : S.map t w ht ≫ E.proj ≫ snd A V = S.map t' w ht' ≫ E.proj ≫ snd A V := by
    rw [S.map_proj_snd, S.map_proj_snd]
  have hl : S.transportPoint p b h = Φ.add p (S.map t w ht) hps :=
    Φ.add_congr rfl (S.map_congr rfl hbb.2 _ _) _ _
  have hr : S.map (((S.transportPoint p b h ≫ E.proj) ≫ fst A V)⁻¹ * (b' ≫ fst A V)) w
      (isClose_displacement h') = S.map t' w ht' := S.map_congr (by rw [hb]) rfl _ _
  have hadd : Φ.add p (S.map t w ht) hps ≫ E.proj ≫ snd A V =
      S.map t' w ht' ≫ E.proj ≫ snd A V := by
    rw [Φ.add_proj_snd, hps, hss]
  have hmul : Φ.add (S.map t w ht) (S.map t' w ht') hss =
      S.map (((p ≫ E.proj) ≫ fst A V)⁻¹ * (b' ≫ fst A V)) w (isClose_displacement h'') := by
    rw [← S.map_mul t t' w ht ht' hss]
    refine S.map_congr ?_ rfl _ _
    change _ * ((b ≫ fst A V)⁻¹ * (b' ≫ fst A V)) = _
    rw [mul_assoc, mul_inv_cancel_left]
  exact (Φ.add_congr hl hr _ hadd).trans
    ((Φ.assoc he₀ _ _ _ hps hss).trans (Φ.add_congr rfl hmul _ _))

include he₀ in
/-- The transport of a formal section along related points. -/
def transport : Transport E.proj (IsCloseFst (A := A) (V := V)) where
  map p b h := S.transportPoint p b h
  map_proj p b h := S.transportPoint_proj p b h
  comp_map φ p b h h' := S.comp_transportPoint φ p b h h'
  map_self p h := S.transportPoint_self he₀ p h
  map_map p b b' h h' h'' := S.transportPoint_trans he₀ p b b' h h' h''

@[simp]
theorem transport_map (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b) :
    (S.transport he₀).map p b h = S.transportPoint p b h :=
  rfl

/-- **The transport commutes with the action.** -/
theorem transport_act (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b) (h') :
    (S.transport he₀).map (lift p g ≫ E.act) b h' =
      lift ((S.transport he₀).map p b h) g ≫ E.act := by
  have hp : (lift p g ≫ E.act) ≫ E.proj = p ≫ E.proj := by
    rw [Category.assoc, E.act_proj, lift_fst_assoc]
  simp only [transport_map, transportPoint]
  refine (Φ.add_congr rfl (S.map_congr (by rw [hp]) rfl _ (isClose_displacement h)) _ ?_).trans
    (Φ.add_act_left _ _ g _ _)
  rw [S.map_proj_snd, ← Category.assoc, hp, h.2]

/-- A rearrangement of four summands. -/
theorem add_add_add_comm (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    {Z : Over (Spec (CommRingCat.of k))} (p q r s : Z ⟶ E.tot)
    (hpq : p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V)
    (hqr : q ≫ E.proj ≫ snd A V = r ≫ E.proj ≫ snd A V)
    (hrs : r ≫ E.proj ≫ snd A V = s ≫ E.proj ≫ snd A V) :
    Φ.add (Φ.add p q hpq) (Φ.add r s hrs) (by rw [Φ.add_proj_snd, Φ.add_proj_snd, hpq, hqr]) =
      Φ.add (Φ.add p r (hpq.trans hqr)) (Φ.add q s (hqr.trans hrs))
        (by rw [Φ.add_proj_snd, Φ.add_proj_snd, hpq]) := by
  have hqs := hqr.trans hrs
  have hrqs : r ≫ E.proj ≫ snd A V = Φ.add q s hqs ≫ E.proj ≫ snd A V := by
    rw [Φ.add_proj_snd, hqr]
  have hqrs : q ≫ E.proj ≫ snd A V = Φ.add r s hrs ≫ E.proj ≫ snd A V := by
    rw [Φ.add_proj_snd, hqr]
  have key : Φ.add q (Φ.add r s hrs) hqrs = Φ.add r (Φ.add q s hqs) hrqs := by
    rw [← Φ.assoc he₀ q r s hqr hrs, ← Φ.assoc he₀ r q s hqr.symm hqs]
    exact Φ.add_congr (Φ.comm he₀ _ _ _) rfl _ _
  exact (Φ.assoc he₀ p q _ hpq hqrs).trans ((Φ.add_congr rfl key _
    (by rw [Φ.add_proj_snd, hpq, hqr])).trans (Φ.assoc he₀ p r _ (hpq.trans hqr) hrqs).symm)

/-- **The transport commutes with the addition.** -/
theorem transport_add (p q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) (hpq)
    (b b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V) (h : IsCloseFst T (p ≫ E.proj) b)
    (h' : IsCloseFst T (q ≫ E.proj) b') (hbb')
    (h'' : IsCloseFst T (Φ.add p q hpq ≫ E.proj)
      (lift ((b ≫ fst A V) * (b' ≫ fst A V)) (b ≫ snd A V))) :
    (S.transport he₀).map (Φ.add p q hpq) (lift ((b ≫ fst A V) * (b' ≫ fst A V)) (b ≫ snd A V))
        h'' = Φ.add ((S.transport he₀).map p b h) ((S.transport he₀).map q b' h') hbb' := by
  simp only [transport_map, transportPoint]
  have hv' : b' ≫ snd A V = b ≫ snd A V := by
    rw [← h'.2, Category.assoc, ← hpq, ← Category.assoc, h.2]
  have hp : p ≫ E.proj ≫ snd A V = b ≫ snd A V := by rw [← Category.assoc, h.2]
  have hq : q ≫ E.proj ≫ snd A V = b ≫ snd A V := by rw [← hpq, hp]
  have ht := isClose_displacement h
  have ht' := isClose_displacement h'
  have hqr : q ≫ E.proj ≫ snd A V = S.map _ (b ≫ snd A V) ht ≫ E.proj ≫ snd A V := by
    rw [S.map_proj_snd, hq]
  have hrs : S.map _ (b ≫ snd A V) ht ≫ E.proj ≫ snd A V =
      S.map _ (b ≫ snd A V) ht' ≫ E.proj ≫ snd A V := by
    rw [S.map_proj_snd, S.map_proj_snd]
  have hs' := S.map_congr (t := ((q ≫ E.proj) ≫ fst A V)⁻¹ * (b' ≫ fst A V)) rfl hv'
    (isClose_displacement h') ht'
  refine (Φ.add_congr rfl ((S.map_congr ?_ (lift_snd _ _) _
    (by simpa only [mul_one] using ht.mul ht')).trans (S.map_mul _ _ _ _ _ hrs)) _
      (by rw [Φ.add_proj_snd, Φ.add_proj_snd, hpq, hqr])).trans
    ((add_add_add_comm he₀ p q _ _ hpq hqr hrs).trans
      (Φ.add_congr rfl (Φ.add_congr rfl hs'.symm _ (hqr.trans (hrs.trans (by rw [hs'])))) _ _))
  rw [lift_fst, Φ.add_proj, lift_fst, mul_inv_rev, mul_comm (q ≫ E.proj ≫ fst A V)⁻¹,
    Category.assoc, Category.assoc]
  exact mul_mul_mul_comm _ _ _ _

end SchemeTorsor.Addition.FormalSection

end AlgebraicGeometry

end
